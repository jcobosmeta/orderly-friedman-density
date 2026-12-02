"""Fast complete search for orderly Friedman numbers (OEIS A080035), the search behind the
sequence's terms up to 10^7. The density work uses only `ex_in` (in the suffix search of
`orderly_base`). Same rules and caps as the reference checker `friedman/orderly.py` (values are
exact rationals, numerator and denominator below 2^64; `--cap3 96` lets 3-digit
subexpressions reach 2^96, the cap the 7-digit completeness argument needs).

How it works. N is a term if N = L op R at the root, L made by the first i digits and R by the
rest. For each split, the side with fewer values is iterated and the partner the other side would
need is looked up (a + b = t gives b = t − a, a × b = t gives b = t/a, ...; unary minus makes the
signs free). Value sets of strings up to 4 digits are built once, exactly, and kept (on disk in
the gitignored data/cache/orderly/, as numpy arrays). A longer side is never built: "is t in
V(u)" for a 5- or 6-digit u is answered by splitting u the same way, one level down.

Exactness. Values are matched by their residues p·q⁻¹ mod two primes near 2^32, which + − × /
and powers respect exactly. A value that is there always has the right residues, so a lookup can't
miss a hit (no float, no overflow, no cap needed on targets); a false match (odds ~10^-13 per
lookup) only makes a candidate. Every candidate, and every N whose search met a target the residues
can't handle (0, ±1, or a numerator or denominator divisible by a prime), is then decided by
`exact_is_term`: the same splits in Python's exact arithmetic (tested against `orderly.is_term`).

Powers a^b: for a base side of <= 4 digits, a table of every ±a^b (b = −1 or 2 <= |b| <= 64, in
cap) per string, keyed like the sets; b = 1 is a × 1. For a longer base side the target is
exact, so its integer roots are taken directly.

Usage:
  python -m friedman.orderly_fast --digits 2-6 --jobs 4 --bfile b080035.txt
  python -m friedman.orderly_fast --digits 7 --cap3 96 --jobs 4
  python -m friedman.orderly_fast --digits 6 --range 100000 101000 --no-checkpoint   (timing, tests)
Work is done in units of 10,000 consecutive N; each finished unit is appended to
data/checkpoints/orderly_D{D}[_c96].jsonl, and a rerun of the same command skips them.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np

from .orderly import _bits, _chunk, _div, _norm, _rational_root

MAT = 4  # value sets of strings up to this length are materialized
CAP = 64  # cap (bits) of every value of 4 or more digits, and the largest exponent
CAP3 = 64  # cap of 3-digit values (set_cap3; 96 for the 7-digit completeness argument)
OFF = (0, 0, 10, 110, 1110, 11110)  # string id = OFF[len] + int(string), leading zeros included
NSID = OFF[MAT + 1]
P1, P2 = 4094487101, 3601780453  # residues are taken mod these primes
C1, C2, C3 = (np.uint64(c) for c in (0x6FA0C0A329D2A6C3, 0x94DF4539CE8A3A0D, 0x43B0979FB4958D09))
UNIT = 10_000  # numbers per work unit
CHUNK = 1 << 22  # lookups per numpy slice (memory)
CACHE = Path(__file__).resolve().parent.parent / "data" / "cache" / "orderly"
VERSION = 2  # bump when the cached arrays change meaning (2: a + b, a × b normalized, 6 Nov 2026)


def cap_of(length: int) -> int:
    return CAP3 if length == 3 else CAP


def set_cap3(c: int) -> None:
    global CAP3
    if c != CAP3:
        CAP3 = c
        _vals.cache_clear()
        _vals4.cache_clear()


# ---------------------------------------------------------------- exact value sets (Python)

def _pow(a, b: int, cap: int):
    """a^b for an integer b, or None if undefined or past the cap (as orderly._pow)."""
    if a == 0:
        return 0 if b > 0 else None
    if a == 1 or b == 0:
        return 1
    if a == -1:
        return -1 if b % 2 else 1
    if abs(b) > cap or _bits(a) - 1 > cap // abs(b):
        return None
    r = a ** abs(b)
    return _norm(r if b > 0 else Fraction(1) / r)


def _combine(A, B, out: set, cap: int) -> None:
    for a in A:
        for b in B:
            for v in (_norm(a + b), _norm(a * b)):  # Fraction(k, 1) -> k, so k is an exponent
                if _bits(v) <= cap:
                    out.add(v)
            if b != 0:
                v = _div(a, b)
                if _bits(v) <= cap:
                    out.add(v)
            if type(b) is int:
                v = _pow(a, b, cap)
                if v is not None and _bits(v) <= cap:
                    out.add(v)


def _build(s: str) -> frozenset:
    out = set(_chunk(s))
    for i in range(1, len(s)):
        _combine(vals(s[:i]), vals(s[i:]), out, cap_of(len(s)))
    out |= {-v for v in out}
    return frozenset(out)


@lru_cache(maxsize=None)
def _vals(s: str) -> frozenset:
    return _build(s)


@lru_cache(maxsize=2048)
def _vals4(s: str) -> frozenset:
    return _build(s)


def vals(s: str) -> frozenset:
    """Every value of the digit string s (len <= 4), as orderly.values but with cap_of(len)."""
    return _vals(s) if len(s) < MAT else _vals4(s)


# ---------------------------------------------------------------- exact splits

def _nz(u: str) -> bool:
    """Does V(u) have a nonzero value (then also a positive integer, the digit sum)?"""
    return u.strip("0") != ""


def _flog(x) -> float:
    if type(x) is int:
        return math.log(x)
    if Fraction(1, 2) < x < 2:
        return math.log1p(float(x - 1))
    return math.log(x.numerator) - math.log(x.denominator)


def _int_logs(a, t, maxexp: int):
    """Integers b, 1 <= |b| <= maxexp, with a^b = |t| (a > 0, a != 1; t not 0 or ±1)."""
    at = abs(t)
    b0 = _flog(at) / _flog(a)
    if not abs(b0) <= maxexp + 1:
        return ()
    return [b for b in {math.floor(b0), math.ceil(b0)}
            if b != 0 and abs(b) <= maxexp and Fraction(a) ** b == at]


def split_exact(A: str, B: str, t, sub, maxexp: int = CAP) -> bool:
    """Is t in ±(V(A) op V(B)) for some op in + − × / ^ ? The shorter side is iterated
    (exactly); sub(u, x) answers "x in V(u)" for the other side."""
    if t == 0:  # a + b = 0 below; a·b = 0; a/b = 0 and 0^b = 0 need 0 in A and some b != 0
        if sub(A, 0) or sub(B, 0):
            return True
    elif t == 1 or t == -1:  # a^0 = 1 with a != 0; (±1)^b = ±1 (B always makes an integer)
        if (_nz(A) and sub(B, 0)) or sub(A, 1):
            return True
    plain = t != 0 and t != 1 and t != -1
    if len(A) < len(B) or (len(A) == len(B) and len(vals(A)) <= len(vals(B))):
        for a in vals(A):
            if sub(B, t - a):
                return True
            if a > 0 and t != 0:
                if sub(B, _div(t, a)) or sub(B, _div(a, t)):
                    return True
                if plain and a != 1:
                    for b in _int_logs(a, t, maxexp):
                        if sub(B, b):
                            return True
    else:
        for b in vals(B):
            if sub(A, t - b):
                return True
            if b > 0 and t != 0:
                if sub(A, _div(t, b)) or sub(A, _norm(t * b)):
                    return True
                if plain and type(b) is int and b <= maxexp:
                    r = _rational_root(abs(t), b)  # a^b = ±t or a^-b = ±t
                    if r is not None and (sub(A, r) or sub(A, _div(1, r))):
                        return True
    return False


def ex_in(u: str, t) -> bool:
    """Is t in V(u)? Exact, for any length (longer strings by their splits)."""
    if _bits(t) > cap_of(len(u)):
        return False
    if len(u) <= MAT:
        return t in vals(u)
    if u[0] != "0" and abs(t) == int(u):
        return True
    return any(split_exact(u[:i], u[i:], t, ex_in) for i in range(1, len(u)))


def exact_is_term(n: int) -> bool:
    """Same answer as orderly.is_term(n) (at cap 64), much faster for 6+ digits."""
    s = str(n)
    return any(split_exact(s[:i], s[i:], n, ex_in) for i in range(1, len(s)))


# ---------------------------------------------------------------- residues and the cached arrays

def _key(r1, r2, sid):
    """uint64 lookup key of a value with residues (r1, r2) in the set of string id sid."""
    return r1 * C1 + r2 * C2 + sid.astype(np.uint64) * C3


def _powmod(a, e: int, P):
    P = np.uint64(P)
    out = np.ones_like(a)
    a = a % P
    while e:
        if e & 1:
            out = out * a % P
        a = a * a % P
        e >>= 1
    return out


def _residues(pm, qm, P):
    """(p/q mod P, q/p mod P) from p mod P and q mod P (0 where undefined)."""
    iq, ip = _powmod(qm, P - 2, P), _powmod(pm, P - 2, P)
    P = np.uint64(P)
    return pm * iq % P, qm * ip % P


def _pq_mod(vs, P):
    p = np.fromiter((v % P if type(v) is int else v.numerator % P for v in vs), np.uint64, len(vs))
    q = np.fromiter((1 if type(v) is int else v.denominator % P for v in vs), np.uint64, len(vs))
    return p, q


def _cache_dir() -> Path:
    return CACHE / f"v{VERSION}_cap{CAP}_c3{CAP3}"


NAMES = ("H", "E", "Eb", "size", "all_off", "all1", "all2", "half_off", "half1", "half2", "hi1", "hi2")


def build_arrays(verbose=False) -> dict:
    """Value sets of every string of 1-4 digits as residue keys (H), the power table (E, Eb),
    set sizes, and the elements of 1-3-digit sets for iterating (all; half = positive ones, with
    inverses). Takes a few minutes; saved in data/cache/orderly/."""
    t0 = time.perf_counter()
    Hk, Ek, Eb = [], [], []
    size = np.zeros(NSID, np.int64)
    it = {"all": ([], [], []), "half": ([], [], [], [], [])}
    all_cnt = np.zeros(NSID, np.int64)
    half_cnt = np.zeros(NSID, np.int64)
    for L in range(1, MAT + 1):
        for v in range(10**L):
            s = str(v).zfill(L)
            sid = OFF[L] + v
            V = list(_vals(s) if L < MAT else _build(s))
            size[sid] = len(V)
            p1, q1 = _pq_mod(V, P1)
            p2, q2 = _pq_mod(V, P2)
            if (q1 == 0).any() or (q2 == 0).any():
                raise AssertionError(f"{s}: a denominator is divisible by a residue prime")
            r1, i1 = _residues(p1, q1, P1)
            r2, i2 = _residues(p2, q2, P2)
            Hk.append(_key(r1, r2, np.full(len(V), sid)))
            if L < MAT:
                pos = np.fromiter((x > 0 for x in V), bool, len(V))
                if ((p1 == 0) & pos).any() or ((p2 == 0) & pos).any():
                    raise AssertionError(f"{s}: a numerator is divisible by a residue prime")
                all_cnt[sid], half_cnt[sid] = len(V), pos.sum()
                for lst, a in zip(it["all"], (r1, r2)):
                    lst.append(a)
                for lst, a in zip(it["half"], (r1[pos], r2[pos], i1[pos], i2[pos])):
                    lst.append(a)
            # powers ±a^b, b = -1 or 2 <= |b| <= CAP, in cap (a > 0, a != 1; -a gives the same ±)
            e1, e2, eb = [], [], []
            for x in V:
                if x <= 0 or x == 1:
                    continue
                p, q = (x, 1) if type(x) is int else (x.numerator, x.denominator)
                for sign in (1, -1):
                    num, den = (p, q) if sign > 0 else (q, p)
                    for b in range(1, CAP + 1):
                        if b == 1 and sign > 0:
                            continue  # a^1 = a × 1
                        nb, db = num**b, den**b
                        if max(nb.bit_length(), db.bit_length()) > CAP:
                            break
                        for P, e in ((P1, e1), (P2, e2)):
                            e.append(nb % P * pow(db % P, -1, P) % P)
                        eb.append(sign * b)
            if e1:
                a1, a2 = np.array(e1, np.uint64), np.array(e2, np.uint64)
                k = _key(np.concatenate([a1, (np.uint64(P1) - a1) % np.uint64(P1)]),
                         np.concatenate([a2, (np.uint64(P2) - a2) % np.uint64(P2)]), np.full(2 * len(a1), sid))
                Ek.append(k)
                Eb.append(np.array(eb + eb, np.int8))
        if verbose:
            print(f"  sets of {L} digits built, {time.perf_counter() - t0:.0f}s", file=sys.stderr, flush=True)
    H = np.unique(np.concatenate(Hk))
    Ekeys, Ebs = np.concatenate(Ek), np.concatenate(Eb)
    o = np.argsort(Ekeys, kind="stable")
    arr = {"H": H, "E": Ekeys[o], "Eb": Ebs[o], "size": size}
    for name, cnt, lists, cols in (("all", all_cnt, it["all"], ("all1", "all2")),
                                   ("half", half_cnt, it["half"], ("half1", "half2", "hi1", "hi2"))):
        off = np.zeros(NSID + 1, np.int64)
        off[1:] = np.cumsum(cnt)
        arr[f"{name}_off"] = off
        for col, lst in zip(cols, lists):
            arr[col] = np.concatenate(lst)
    d = _cache_dir()
    d.mkdir(parents=True, exist_ok=True)
    for k, a in arr.items():
        np.save(d / f"{k}.npy", a)
    if verbose:
        print(f"  arrays: {len(H):,} values, {len(Ekeys):,} powers, {time.perf_counter() - t0:.0f}s",
              file=sys.stderr, flush=True)
    return arr


_G: dict | None = None


def arrays(verbose=False) -> dict:
    global _G
    d = _cache_dir()
    if _G is None or _G.get("_dir") != d:
        if all((d / f"{k}.npy").exists() for k in NAMES):
            _G = {k: np.load(d / f"{k}.npy", mmap_mode="r") for k in NAMES}
        else:
            _G = build_arrays(verbose)
        _G["_dir"] = d
        _G["len"] = np.repeat(np.arange(MAT + 1), np.diff(OFF))[: NSID].astype(np.int64)
    return _G


# ---------------------------------------------------------------- the search

class _Emitter:
    """Runs the splits of each N exactly down to strings of <= 5 digits, collecting the lookups
    ("x in V(u)", u <= 5 digits) and the splits with both sides <= 4 digits, for numpy."""

    def __init__(self):
        self.q = [[] for _ in range(7)]  # origin, len, value, p mod P1, q mod P1, p mod P2, q mod P2
        self.x = [[] for _ in range(7)]  # origin, sid A, sid B, p mod P1, ...
        self.cand: set[int] = set()
        self.flag: set[int] = set()
        self.o = 0

    def _push(self, lists, a, b, t):
        p, q = (t, 1) if type(t) is int else (t.numerator, t.denominator)
        lists[0].append(self.o)
        lists[1].append(a)
        lists[2].append(b)
        lists[3].append(p % P1)
        lists[4].append(q % P1)
        lists[5].append(p % P2)
        lists[6].append(q % P2)

    def sub(self, u: str, t) -> bool:
        L = len(u)
        if _bits(t) > cap_of(L):
            return False
        if L <= MAT + 1:
            self._push(self.q, L, int(u), t)
        elif u[0] != "0" and abs(t) == int(u):
            self.cand.add(self.o)
        else:
            self.layer(u, t)
        return False

    def layer(self, s: str, t) -> None:
        if t == 0 or t == 1 or t == -1:
            self.flag.add(self.o)
            return
        for i in range(1, len(s)):
            A, B = s[:i], s[i:]
            if len(A) <= MAT and len(B) <= MAT:
                self._push(self.x, OFF[len(A)] + int(A), OFF[len(B)] + int(B), t)
            else:
                split_exact(A, B, t, self.sub)


def _lookup(G, k1, k2, sid):
    H = G["H"]
    key = _key(k1, k2, sid)
    i = np.searchsorted(H, key)
    i[i == len(H)] = 0
    return H[i] == key


def _gather(off, S):
    """(job index, element index) for every element of the sets S (CSR offsets off)."""
    lo = off[S]
    cnt = off[S + 1] - lo
    rep = np.repeat(np.arange(len(S)), cnt)
    first = np.cumsum(cnt) - cnt
    return rep, lo[rep] + np.arange(int(cnt.sum())) - first[rep]


def _expand(G, o, sa, sb, r1, r2, ti1, ti2, hit):
    """Splits with both sides materialized: is t in ±(V(A) op V(B))? Marks hit[origin]."""
    U1, U2 = np.uint64(P1), np.uint64(P2)
    # powers: t = ±a^b with a from A, then b must be in B (rare: done one by one)
    E, Eb = G["E"], G["Eb"]
    if len(E):
        key = _key(r1, r2, sa)
        i = np.searchsorted(E, key)
        i[i == len(E)] = 0
        for j in np.nonzero(E[i] == key)[0]:
            if hit[o[j]]:
                continue
            k = int(i[j])
            while k < len(E) and E[k] == key[j]:
                b = int(Eb[k])
                if _lookup(G, np.array([b % P1], np.uint64), np.array([b % P2], np.uint64), sb[j:j + 1])[0]:
                    hit[o[j]] = True
                    break
                k += 1
    la, lb = G["len"][sa], G["len"][sb]
    size = G["size"]
    iterA = (la < MAT) & ((lb == MAT) | (size[sa] <= size[sb]))
    S, O = np.where(iterA, sa, sb), np.where(iterA, sb, sa)
    # t − e for every element e of the iterated side; t / e and (t·e or e/t) for e > 0
    for kind in ("all", "half"):
        off = G[f"{kind}_off"]
        cum = np.cumsum(off[S + 1] - off[S])
        start = 0
        while start < len(S):
            base = int(cum[start - 1]) if start else 0
            stop = max(start + 1, int(np.searchsorted(cum, base + CHUNK, side="right")))
            sl = slice(start, stop)
            rep, idx = _gather(off, S[sl])
            rep += start
            oo, sid = o[rep], O[rep]
            if kind == "all":
                e1, e2 = G["all1"][idx], G["all2"][idx]
                h = _lookup(G, (r1[rep] + U1 - e1) % U1, (r2[rep] + U2 - e2) % U2, sid)
            else:
                e1, e2 = G["half1"][idx], G["half2"][idx]
                h = _lookup(G, r1[rep] * G["hi1"][idx] % U1, r2[rep] * G["hi2"][idx] % U2, sid)
                m = iterA[rep]
                x1 = np.where(m, ti1[rep], r1[rep])
                x2 = np.where(m, ti2[rep], r2[rep])
                h |= _lookup(G, e1 * x1 % U1, e2 * x2 % U2, sid)
            hit[oo[h]] = True
            start = stop


def _arr(lst, dt=np.int64):
    return np.array(lst, dtype=dt)


def _resolve(G, em: _Emitter, n: int):
    """hit, flag (bool per origin) from the emitter's lookups and splits."""
    hit = np.zeros(n, bool)
    flag = np.zeros(n, bool)
    for i in em.cand:
        hit[i] = True
    for i in em.flag:
        flag[i] = True
    U1, U2 = np.uint64(P1), np.uint64(P2)
    jobs = []  # (o, sa, sb, pm1, qm1, pm2, qm2) arrays

    if em.q[0]:
        o, L, v = _arr(em.q[0]), _arr(em.q[1]), _arr(em.q[2])
        pm1, qm1, pm2, qm2 = (_arr(a, np.uint64) for a in em.q[3:])
        bad = (qm1 == 0) | (qm2 == 0)
        flag[o[bad]] = True
        r1, _ = _residues(pm1, qm1, P1)
        r2, _ = _residues(pm2, qm2, P2)
        m = (L <= MAT) & ~bad
        h = _lookup(G, r1[m], r2[m], (_arr(OFF)[L[m]] + v[m]))
        hit[o[m][h]] = True
        m5 = (L == MAT + 1) & ~bad
        o5, v5, r15, r25 = o[m5], v[m5], r1[m5], r2[m5]
        c1, c2 = (v5 % P1).astype(np.uint64), (v5 % P2).astype(np.uint64)
        chunk = (v5 >= 10**MAT) & (((r15 == c1) & (r25 == c2)) | ((r15 == (U1 - c1) % U1) & (r25 == (U2 - c2) % U2)))
        hit[o5[chunk]] = True
        for i in range(1, MAT + 1):
            d = 10 ** (MAT + 1 - i)
            jobs.append((o5, OFF[i] + v5 // d, OFF[MAT + 1 - i] + v5 % d,
                         pm1[m5], qm1[m5], pm2[m5], qm2[m5]))
    if em.x[0]:
        jobs.append(tuple(_arr(a) for a in em.x[:3]) + tuple(_arr(a, np.uint64) for a in em.x[3:]))
    if not jobs:
        return hit, flag
    o, sa, sb, pm1, qm1, pm2, qm2 = (np.concatenate(c) for c in zip(*jobs))
    r1, ti1 = _residues(pm1, qm1, P1)
    r2, ti2 = _residues(pm2, qm2, P2)
    special = (pm1 == 0) | (qm1 == 0) | (pm2 == 0) | (qm2 == 0) \
        | ((r1 == 1) & (r2 == 1)) | ((r1 == U1 - 1) & (r2 == U2 - 1))
    flag[o[special]] = True
    k = ~special & ~hit[o]
    _expand(G, o[k], sa[k], sb[k], r1[k], r2[k], ti1[k], ti2[k], hit)
    return hit, flag


def search_many(ns, stats: dict | None = None) -> list[int]:
    """The terms among the numbers ns (each of 2 to 7 digits)."""
    ns = list(ns)
    assert all(10 <= n < 10**7 for n in ns)
    G = arrays()
    em = _Emitter()
    t0 = time.perf_counter()
    for i, n in enumerate(ns):
        em.o = i
        em.layer(str(n), n)
    t1 = time.perf_counter()
    hit, flag = _resolve(G, em, len(ns))
    t2 = time.perf_counter()
    terms = [ns[i] for i in np.nonzero(hit | flag)[0] if exact_is_term(ns[i])]
    t3 = time.perf_counter()
    if stats is not None:
        for k, v in (("n", len(ns)), ("cand", int(hit.sum())), ("flag", int((flag & ~hit).sum())),
                     ("n_terms", len(terms)), ("t_exact_layer", t1 - t0), ("t_numpy", t2 - t1),
                     ("t_confirm", t3 - t2)):
            stats[k] = stats.get(k, 0) + v
    return sorted(terms)


def search_range(lo: int, hi: int, stats: dict | None = None) -> list[int]:
    """Every term in [lo, hi)."""
    return search_many(range(lo, hi), stats)


def _unit(lo, hi, cap3):
    set_cap3(cap3)
    st: dict = {}
    t = time.perf_counter()
    terms = search_range(lo, hi, st)
    st["secs"] = round(time.perf_counter() - t, 1)
    return lo, hi, terms, st


def _init(cap3):
    set_cap3(cap3)
    arrays()


def checkpoint_path(D: int, cap3: int) -> Path:
    from . import store
    return store.DATA / "checkpoints" / f"orderly_D{D}{'' if cap3 == CAP else f'_c{cap3}'}.jsonl"


def search(D: int, jobs: int = 1, checkpoint: Path | None = None, verbose=False,
           lo: int | None = None, hi: int | None = None) -> list[int]:
    """Every term with D digits (or in [lo, hi)), in units of UNIT numbers. Finished units are
    appended to the checkpoint (if given) and skipped when it's run again."""
    lo = 10 ** (D - 1) if lo is None else lo
    hi = 10**D if hi is None else hi
    units = [(a, min(hi, a + UNIT)) for a in range(lo, hi, UNIT)]
    done: dict[int, list] = {}
    if checkpoint is not None and checkpoint.exists():
        for line in checkpoint.read_text().splitlines():
            e = json.loads(line)
            # before 5 Nov 2026 the stats' term count overwrote the list: such lines are redone,
            # and so are lines from older value sets (VERSION)
            if (e.get("cap", CAP) == CAP and e.get("cap3", 64) == CAP3 and isinstance(e["terms"], list)
                    and e.get("v", 1) == VERSION):
                done[(e["lo"], e["hi"])] = e["terms"]
    terms = [t for u in units if u in done for t in done[u]]
    todo = [u for u in units if u not in done]
    say = (lambda *a: print(*a, file=sys.stderr, flush=True)) if verbose else (lambda *a: None)
    if done:
        say(f"  D = {D}: {len(units) - len(todo)} of {len(units)} units from the checkpoint")
    t0 = time.perf_counter()
    tot: dict = {}

    def finish(r, k):
        a, b, ts, st = r
        terms.extend(ts)
        for key, v in st.items():
            tot[key] = tot.get(key, 0) + v
        if checkpoint is not None:
            checkpoint.parent.mkdir(parents=True, exist_ok=True)
            with open(checkpoint, "a") as f:
                f.write(json.dumps({"lo": a, "hi": b, "cap": CAP, "cap3": CAP3, "v": VERSION, **st, "terms": ts}) + "\n")
        say(f"  D = {D}: unit {a}..{b - 1}: {len(ts)} terms, {st['cand']} candidates, {st['flag']} "
            f"flagged, {st['secs']}s ({k}/{len(todo)}, {time.perf_counter() - t0:.0f}s)")

    if jobs > 1 and len(todo) > 1:
        from concurrent.futures import ProcessPoolExecutor, as_completed
        with ProcessPoolExecutor(jobs, initializer=_init, initargs=(CAP3,)) as pool:
            futs = [pool.submit(_unit, a, b, CAP3) for a, b in todo]
            for k, fu in enumerate(as_completed(futs), 1):
                finish(fu.result(), k)
    else:
        for k, (a, b) in enumerate(todo, 1):
            finish(_unit(a, b, CAP3), k)
    if tot:
        say(f"  D = {D}: {tot.get('n', 0):,} numbers, exact layer {tot['t_exact_layer']:.0f}s, numpy "
            f"{tot['t_numpy']:.0f}s, confirm {tot['t_confirm']:.0f}s ({tot['cand']} candidates, "
            f"{tot['flag']} flagged)")
    return sorted(terms)


def write_bfile(path: str, terms: list[int], maxD: int, seconds: float) -> None:
    with open(path, "w", encoding="ascii", newline="\n") as f:
        f.write("# A080035: Orderly Friedman numbers.\n")
        f.write(f"# Table of n, a(n) for n = 1..{len(terms)}: all terms < 10^{maxD}.\n")
        f.write("# Rules: the digits of n in order, concatenation of original digits only (no leading zeros),\n")
        f.write("# + - * / ^ with brackets, unary minus, integer exponents only, 0^0 undefined.\n")
        cap = f"2^{CAP}" + (f" (2^{CAP3} for subexpressions of 3 digits)" if CAP3 != CAP else "")
        f.write(f"# Exhaustive search keeping every subexpression value p/q with |p|, q < {cap}\n")
        f.write(f"# (about {seconds / 3600:.1f} h).\n")  # for readers: no commands or files
        for i, n in enumerate(terms, 1):
            f.write(f"{i} {n}\n")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--digits", default="2-6", help="digit count or range, e.g. 6 or 2-6 (at most 7)")
    ap.add_argument("--jobs", type=int, default=1, help="processes (default 1)")
    ap.add_argument("--cap3", type=int, default=64, help="cap in bits of 3-digit values (default 64)")
    ap.add_argument("--bfile", help="write the terms as an OEIS b-file (needs digits from 2)")
    ap.add_argument("--range", nargs=2, type=int, metavar=("LO", "HI"), help="only N in [LO, HI)")
    ap.add_argument("--no-checkpoint", action="store_true")
    ap.add_argument("--build", action="store_true", help="only build the cached value sets")
    args = ap.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    set_cap3(args.cap3)
    t0 = time.perf_counter()
    arrays(verbose=True)
    if args.build:
        return 0
    a, _, b = args.digits.partition("-")
    Ds = list(range(int(a), int(b or a) + 1))
    assert 2 <= Ds[0] and Ds[-1] <= 7, "digit counts 2..7"
    if args.bfile and Ds[0] != 2:
        ap.error("--bfile needs every digit count from 2")
    terms = []
    for D in Ds:
        lo, hi = (args.range if args.range else (None, None))
        ck = None if args.no_checkpoint or args.range else checkpoint_path(D, CAP3)
        ts = search(D, args.jobs, ck, verbose=True, lo=lo, hi=hi)
        print(f"D = {D}: {len(ts)} terms")
        terms += ts
    seconds = time.perf_counter() - t0
    print(f"{len(terms)} terms in {seconds:.0f}s")
    if len(terms) <= 200:
        print(", ".join(map(str, terms)))
    if args.bfile:
        write_bfile(args.bfile, terms, Ds[-1], seconds)
        print(f"Wrote {args.bfile}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
