"""Export the base-8 witnesses behind `Base8Counts` as packed Lean data (`OrderlyFriedman/Pack8/`).

Pattern 357, pieces of up to 7 digits, values below 2^64. For each phase and length, every positive
integer that the piece makes and no shorter piece of the same phase makes, with one expression
(197,868 in all, the same sets as `code/friedman/orderly_check.py`), packed as described in
`OrderlyFriedman/PackCheck.lean`: 148 bits per witness (value, length, tag, postfix program).

The pairs (x, U) with x ∤ U can't be listed (30.7 billion). Each x gets a tag t | x from TAGS;
the u it can divide are among those with t | u whose bucket (four per power of 2) is not below
x's. The witnesses are cut into chunks of one phase and one bucket, each with its counts by tag;
Lean adds up the products (`OrderlyFriedman/PackCount.lean`). This script checks first that the
bound reaches every entry of `tw8`.

Lean checks every witness, every count and the total: this script only proposes. It imports
nothing outside the standard library.

Usage (from the repo root):  python scripts/export_pack8.py [--write]     (about 1 minute)
"""

from __future__ import annotations

import ast
import os
import re
import sys
from math import gcd

BASE, PAT, P, MAX_LEN, CAP = 8, (3, 5, 7), 3, 7, 1 << 64
TAGS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28,
        29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 47, 59]
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
CHUNK = 300      # witnesses per chunk, at most
PER_FILE = 5000  # witnesses per file, about
RADIX = 1 << 40
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "OrderlyFriedman", "Pack8")

# ---------------------------------------------------------------- the values, with programs

_memo: dict = {}


def power(n, d, e):
    """(n/d)^e in lowest terms, or None if undefined or past the cap."""
    if e == 0:
        return None if n == 0 else (1, 1)
    if n == 0:
        return (0, 1) if e > 0 else None
    if d == 1 and abs(n) == 1:
        return (1, 1) if (n == 1 or e % 2 == 0) else (-1, 1)
    k, m = abs(e), abs(n)
    if (m.bit_length() - 1) * k >= 64 or (d.bit_length() - 1) * k >= 64:
        return None
    a, b = m**k, d**k
    if a >= CAP or b >= CAP:
        return None
    if n < 0 and k % 2:
        a = -a
    if e > 0:
        return (a, b)
    return (b, a) if a > 0 else (-b, -a)


def values(h, L):
    """(n, d) -> a postfix program (hex digits, first symbol first) for the piece of phase h and
    length L. At the full length only positive integers are kept."""
    if (h, L) in _memo:
        return _memo[h, L]
    last = L == MAX_LEN
    out = {}
    v = 0
    for i in range(L):
        v = v * BASE + PAT[(h + i) % P]
    out[v, 1] = str(L)

    def put(n, d, prog):
        if last and (n <= 0 or n % d):
            return
        g = gcd(n, d)
        q = (n // g, d // g)
        if q not in out and -CAP < q[0] < CAP and q[1] < CAP:
            out[q] = prog

    for i in range(1, L):
        A, C = values(h, i), values((h + i) % P, L - i)
        for (an, ad), ea in A.items():
            for (bn, bd), eb in C.items():
                e = ea + eb
                put(an * bd + bn * ad, ad * bd, e + "8")
                put(an * bn, ad * bd, e + "a")
                if bn > 0:
                    put(an * bd, ad * bn, e + "b")
                elif bn < 0:
                    put(-an * bd, -ad * bn, e + "b")
                if bd == 1:
                    q = power(an, ad, bn)
                    if q is not None:
                        put(*q, e + "c")
    if not last:
        for (n, d), e in list(out.items()):
            if (-n, d) not in out:
                out[-n, d] = e[:-1] if e[-1] == "d" else e + "d"
    _memo[h, L] = out
    return out


def iroot(n, k):
    lo, hi = 1, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m**k <= n:
            lo = m
        else:
            hi = m - 1
    return lo


def perfect_power(n):
    return any(iroot(n, k)**k == n for k in PRIMES)


# ---------------------------------------------------------------- buckets and tags

def bucket(v):
    e = v.bit_length() - 1
    return 4 * e + (((v << 2) >> e) & 3)


def bucket_lo(b):
    """The smallest v in bucket b or above."""
    e, r = divmod(b, 4)
    return -(-(4 + r) * 2**e // 4)


def witnesses():
    """Per phase: (v, L, tag, program), sorted by v."""
    W = []
    for h in range(P):
        seen: set = set()
        ws = []
        for L in range(1, MAX_LEN + 1):
            new = {n: e for (n, d), e in values(h, L).items() if d == 1 and n > 0 and n not in seen}
            seen |= set(new)
            ws += [(v, L, e) for v, e in new.items()]
        ws.sort()
        W.append(ws)
    # divs[t][b]: the long u (6 or 7 digits, any phase) in bucket b or above that t divides
    divs = {t: [0] * 257 for t in TAGS}
    for ws in W:
        for v, L, _ in ws:
            if v >= 2 and L >= 6:
                b = bucket(v)
                for t in TAGS:
                    if v % t == 0:
                        divs[t][b] += 1
    for t in TAGS:
        for b in range(255, -1, -1):
            divs[t][b] += divs[t][b + 1]
    out = []
    for ws in W:
        row = []
        for v, L, e in ws:
            t = 0
            if v >= 2 and not perfect_power(v):
                b = bucket(v)
                t = min((t for t in TAGS if v % t == 0), key=lambda t: divs[t][b])
            row.append((v, L, t, e))
        out.append(row)
    return out


def chunks(W):
    """Groups (one per bucket, from the top) of chunks (h, lo, hi, entries)."""
    by = {}
    for h in range(P):
        for w in W[h]:
            by.setdefault(bucket(w[0]), {}).setdefault(h, []).append(w)
    groups = []
    for b in sorted(by, reverse=True):
        g = []
        for h in sorted(by[b]):
            ws = by[b][h]
            k = -(-len(ws) // CHUNK)
            cuts = [i * len(ws) // k for i in range(k + 1)]
            parts = [ws[cuts[i]:cuts[i + 1]] for i in range(k)]
            los = [bucket_lo(b)] + [p[0][0] for p in parts[1:]] + [bucket_lo(b + 1)]
            g += [(h, los[i], los[i + 1], parts[i]) for i in range(k)]
        groups.append((bucket_lo(b), g))
    return groups


def wsum(m, ws):
    return sum(RADIX ** (m * (7 - w[1])) for w in ws)


def stats(ws):
    su = [wsum(7, [w for w in ws if w[0] % t == 0 and w[0] >= 2]) for t in TAGS]
    sx = [wsum(1, [w for w in ws if w[2] == t]) for t in TAGS]
    return su, sx, wsum(1, ws), wsum(1, [w for w in ws if w[0] >= 73])


def bad_total(groups, S):
    """Σ over the pairs (x, u) that the tags can't exclude, packed (`PackCount.lean`, `go`)."""
    acc, total = [0] * len(TAGS), 0
    for gi, (_, g) in enumerate(groups):
        for ci, (h, *_r) in enumerate(g):
            for i, s in enumerate(S[gi][ci][0]):
                acc[i] += s * RADIX ** (49 * h)
        for ci, (h, *_r) in enumerate(g):
            total += RADIX ** (147 * h) * sum(x * a for x, a in zip(S[gi][ci][1], acc))
    return total


def field(n, i):
    return n >> (40 * i) & (RADIX - 1)


def table(name):
    s = open(os.path.join(ROOT, "OrderlyFriedman", "Cert8", "Tables.lean"), encoding="utf-8").read()
    return ast.literal_eval(re.search(rf"def {name} : [^\n]*? := (\[.*)", s)[1])


# ---------------------------------------------------------------- Lean

def pack(ws):
    n = 0
    for v, L, t, e in reversed(ws):
        prog = int(e[::-1], 16)
        assert len(e) <= 18 and v < 2**64
        n = n << 148 | v | L << 64 | t << 68 | prog << 76
    return n


def num(n):
    return str(n) if n < 10**6 else hex(n)


def nums(xs):
    return "[" + ", ".join(map(num, xs)) + "]"


HEAD = "(generated by scripts/export_pack8.py; don't edit)"


def main() -> int:
    W = witnesses()
    print("witnesses:", [len(w) for w in W], sum(map(len, W)))
    groups = chunks(W)
    S = [[stats(c[3]) for c in g] for _, g in groups]
    T = bad_total(groups, S)
    n = {(h, L): (sum(1 for w in W[h] if w[1] == L and w[2]), sum(1 for w in W[h] if w[1] == L and w[0] >= 2))
         for h in range(P) for L in range(1, 8)}
    tw = table("tw8")
    room = min(n[h, L1][0] * n[g, Lu][1] - field(T, 147 * h + 49 * g + 7 * (7 - Lu) + 7 - L1) - tw[h][L1][g][Lu]
               for h in range(P) for L1 in range(1, 8) for g in range(P) for Lu in range(1, 8))
    print(f"{sum(len(g) for _, g in groups)} chunks in {len(groups)} buckets; least room over tw8: {room}")
    if room < 0:
        return 1
    if "--write" not in sys.argv:
        return 0
    os.makedirs(OUT, exist_ok=True)
    files, cur, size = [], [], 0
    for gi, (_, g) in enumerate(groups):
        for ci, c in enumerate(g):
            cur.append((gi, ci))
            size += len(c[3])
            if size >= PER_FILE:
                files.append(cur)
                cur, size = [], 0
    if cur:
        files.append(cur)
    for k, part in enumerate(files):
        lines = ["/-", f"# Base-8 packed witnesses, part {k} {HEAD}", "",
                 "Each chunk (`Ch`, `PackCheck.lean`): witnesses of one phase and one bucket of values, with",
                 "their counts by tag. The kernel checks each chunk on its own.", "-/",
                 "import OrderlyFriedman.PackCheck", "", "namespace OrderlyFriedman.Pack8", "open Pack", ""]
        for gi, ci in part:
            h, lo, hi, ws = groups[gi][1][ci]
            su, sx, sa, sz = S[gi][ci]
            lines += [f"def c{gi}_{ci} : Ch := ⟨{h}, {num(lo)}, {num(hi)}, {len(ws)},", f"  {hex(pack(ws))},",
                      f"  {nums(su)},", f"  {nums(sx)}, {num(sa)}, {num(sz)}⟩",
                      f"theorem c{gi}_{ci}_ok : c{gi}_{ci}.ok = true := by decide +kernel", ""]
        lines.append("end OrderlyFriedman.Pack8")
        with open(os.path.join(OUT, f"W{k:02d}.lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(lines) + "\n")
    lines = ["/-", f"# Base-8 packed witnesses: all the chunks {HEAD}", "",
             "`gs8`: the chunks by bucket of values, from the top, each bucket with its lower end.", "-/"]
    lines += [f"import OrderlyFriedman.Pack8.W{k:02d}" for k in range(len(files))]
    lines += ["", "namespace OrderlyFriedman.Pack8", "open Pack", ""]
    for gi, (lo, g) in enumerate(groups):
        names = [f"c{gi}_{ci}" for ci in reversed(range(len(g)))]  # each phase downwards (`ordOk`)
        lines += [f"def g{gi} : ℕ × List Ch := ({num(lo)}, [{', '.join(names)}])",
                  f"theorem g{gi}_ok : g{gi}.2.all Ch.ok = true := by",
                  f"  simp only [g{gi}, List.all_cons, List.all_nil, {', '.join(x + '_ok' for x in names)}, Bool.and_self]"]
    G = [f"g{gi}" for gi in range(len(groups))]
    lines += ["", f"def gs8 : List (ℕ × List Ch) := [{', '.join(G)}]", "",
              "set_option maxRecDepth 20000 in",
              "theorem gs8_ok : gs8.all (fun g => g.2.all Ch.ok) = true := by",
              f"  simp only [gs8, List.all_cons, List.all_nil, {', '.join(x + '_ok' for x in G)}, Bool.and_self]", "",
              "/-- The pairs that the tags can't exclude, counted by phases and lengths, packed. -/",
              f"def bad8 : ℕ := {hex(T)}", "",
              "/-! Per phase, packed by length: all values, `x`, `u` (7 digits per length), `z ≥ 73`. -/"]
    for name, f in (("a", lambda s: s[2]), ("x", lambda s: sum(s[1])), ("u", lambda s: s[0][0]),
                    ("z", lambda s: s[3])):
        tot = [sum(f(S[gi][ci]) for gi, (_, g) in enumerate(groups) for ci, c in enumerate(g) if c[0] == h)
               for h in range(P)]
        lines.append(f"def t{name}8 : List ℕ := {nums(tot)}")
    lines += ["", "end OrderlyFriedman.Pack8"]
    with open(os.path.join(OUT, "All.lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")
    print(f"wrote {len(files)} files and All.lean in {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
