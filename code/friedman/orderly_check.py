"""A second, independent implementation of A080035's value sets, for checking the others.
Write-up: notes/density.md ("An independent check").

It shares no code with `friedman/orderly.py`, `orderly_base.py`, `orderly_engine.py` or
`orderly_big.py` (it imports nothing from the package), it is short enough to read in one
sitting (the value sets are about 60 lines; the whole file, with both certificates, the command
line and the comments, about 340), and it works at any cap, in exact Fractions. It is slow: fine
for pieces of up to 6 digits (7 digits at cap 4096 takes about 5 minutes per piece).

What it does:

- `values(dig, base, cap)`: every value of a digit string with A080035's rules (chunks without
  leading zeros, + - x / and powers with integer exponents, brackets, unary minus; 0^0 and
  division by zero are undefined), keeping only values whose numerator and denominator are
  below 2^cap at every step of the expression.
- `piece_counts(base, pattern, max_len)`: for each phase and length, the integers >= 2 that are
  not perfect powers and are new at that length (Brand's Q).
- `towers_certificate(base, Q)`: the exact step of Brand's lemma, a positive rational vector v
  with M v > v for M[h][h'] = sum over L with h + L = h' (mod |pattern|) of Q[h][L] / base^L.
  With pattern 234 and pieces of up to 6 digits it passes in base 5: an independent proof that
  the orderly Friedman numbers have density 1 in base 5.
- `nested_certificate(base, pattern, max_len)` (`--nested`): the nested slot encoding x^E·u + y
  of bases 6, 7 and 8, written again from its definition (tables, x-u pairs by trying every
  pair, the level map and its exact check). It passes in bases 6, 7 and 8 with the same radii
  as `orderly_base --cert`. The decoding lemma (Matveev's bound) is mathematics, not code.
- `--compare`: the sizes of the sets and the exact counts of integers, x values (not perfect
  powers) and u values (>= 2) of each piece, to set against the lines the fingerprint engine
  prints (`python -m friedman.orderly_big --cert 9 357 --max-len 9`). The engine's sets must have
  the same size, and its certified counts must not be higher.

Results (16 Nov 2026): base 5 gives the counts of density.md exactly and passes (2 s). The
nested certificate passes in base 6 (pattern 345, level 2, radius 2.909), base 7 (3456, level 2,
1.244) and base 8 (357, 7-digit pieces, level 7, radii 0.810 … 1.010), as in density.md. On 163
strings in bases 2 to 16 the sets equal the compiled engine's. In base 9 at cap 4096, pattern
357, pieces of up to 6 digits: the same set sizes as the fingerprint engine, whose integer, x
and u counts are equal or a little lower (it counts only what it can certify). At 7 digits the
engine has 4, 24 and 26 values fewer than the exact 872,042, 884,910 and 867,581 (probably because
its cap acts on upper bounds of the sizes): the safe direction.

Usage:
  python -m friedman.orderly_check 5 234 6                     # base 5, Brand's towers: counts and certificate (2 s)
  python -m friedman.orderly_check 6 345 6 --nested            # base 6, nested slots (6 s); 7 3456 6 (13 s)
  python -m friedman.orderly_check 8 357 7 --nested            # base 8 (~4 min)
  python -m friedman.orderly_check 9 357 6 --cap 4096 --compare   # set sizes and exact counts (~1 min)
"""

from __future__ import annotations

import argparse
import sys
import time
from fractions import Fraction


def power(a: Fraction, e: int, cap: int):
    """a^e for a rational a and an integer e, or None if undefined or past the cap."""
    if e == 0:
        return None if a == 0 else Fraction(1)
    if a == 0:
        return Fraction(0) if e > 0 else None
    if abs(a) == 1:
        return Fraction(1) if (a == 1 or e % 2 == 0) else Fraction(-1)
    n, d, k = abs(a.numerator), a.denominator, abs(e)
    # n^k >= 2^((bits(n) - 1)·k): skip the powers that are certainly too big
    if (n > 1 and (n.bit_length() - 1) * k >= cap) or (d > 1 and (d.bit_length() - 1) * k >= cap):
        return None
    N, Dn = n**k, d**k
    if N >> cap or Dn >> cap:
        return None
    sign = -1 if (a < 0 and k % 2) else 1
    return Fraction(sign * N, Dn) if e > 0 else Fraction(sign * Dn, N)


class Values:
    """Value sets of digit tuples in one base at one cap, memoized."""

    def __init__(self, base: int, cap: int = 64):
        self.base, self.cap = base, cap
        self._memo: dict[tuple, frozenset] = {}

    def __call__(self, dig: tuple) -> frozenset:
        got = self._memo.get(dig)
        if got is not None:
            return got
        cap = self.cap
        out = set()
        if dig[0] != 0 or len(dig) == 1:  # the whole string as one chunk
            v = 0
            for d in dig:
                v = v * self.base + d
            if not v >> cap:
                out.add(Fraction(v))
        for i in range(1, len(dig)):  # the last operation joins dig[:i] and dig[i:]
            A, B = self(dig[:i]), self(dig[i:])
            for a in A:
                for b in B:
                    for v in (a + b, a * b):  # a - b is a + (-b): both sets hold both signs
                        if not (abs(v.numerator) >> cap or v.denominator >> cap):
                            out.add(v)
                    if b != 0:
                        v = a / b
                        if not (abs(v.numerator) >> cap or v.denominator >> cap):
                            out.add(v)
                    if b.denominator == 1:
                        v = power(a, b.numerator, cap)
                        if v is not None:
                            out.add(v)
        out |= {-v for v in out}  # unary minus
        self._memo[dig] = frozenset(out)
        return self._memo[dig]


def values(dig: tuple, base: int, cap: int = 64) -> frozenset:
    return Values(base, cap)(tuple(dig))


def perfect_power(n: int) -> bool:
    """n = c^k for some c >= 2, k >= 2 (exact, by bisection on c for each k)."""
    bits = n.bit_length()
    for k in range(2, bits + 1):
        lo, hi = 1, 1 << (bits // k + 1)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid**k <= n:
                lo = mid
            else:
                hi = mid - 1
        if lo >= 2 and lo**k == n:
            return True
    return False


def piece_stats(base: int, pattern, max_len: int, cap: int = 64, verbose: bool = False) -> list[list[dict]]:
    """Per phase h and length L (index L - 1): 'values' (the nonnegative half of the set),
    'integers' (nonnegative), 'new' (integers not made by a shorter piece from the same phase),
    'nonzero' (new integers >= 1), 'u' (new integers >= 2) and 'x' (new integers >= 2 that are
    not perfect powers)."""
    pattern = tuple(pattern)
    P = len(pattern)
    V = Values(base, cap)
    out = []
    for h in range(P):
        seen: set = set()
        row = []
        for L in range(1, max_len + 1):
            t0 = time.perf_counter()
            vs = V(tuple(pattern[(h + i) % P] for i in range(L)))
            nonneg = [v for v in vs if v >= 0]
            ints = {v.numerator for v in nonneg if v.denominator == 1}
            new = ints - seen
            seen |= ints
            row.append({"values": len(nonneg), "integers": len(ints), "new": len(new),
                        "nonzero": sum(1 for v in new if v >= 1), "u": sum(1 for v in new if v >= 2),
                        "x": sum(1 for v in new if v >= 2 and not perfect_power(v))})
            if verbose:
                s = row[-1]
                print(f"  h{h} L{L}: {s['values']:,} values, {s['integers']:,} integers ({s['new']:,} new): "
                      f"x {s['x']:,}, u {s['u']:,}  [{time.perf_counter() - t0:.1f}s]", flush=True)
        out.append(row)
    return out


def piece_counts(base: int, pattern, max_len: int, cap: int = 64) -> list[list[int]]:
    """Brand's Q[h][L - 1]: new radical-free values of the piece of phase h and length L."""
    return [[s["x"] for s in row] for row in piece_stats(base, pattern, max_len, cap)]


def towers_certificate(base: int, Q: list[list[int]]):
    """(passed, v): a positive rational vector v with M v > v entry by entry, found by power
    iteration and checked in exact arithmetic. M is the matrix of the module docstring."""
    P = len(Q)
    M = [[Fraction(0)] * P for _ in range(P)]
    for h in range(P):
        for L, q in enumerate(Q[h], 1):
            M[h][(h + L) % P] += Fraction(q, base**L)
    v = [Fraction(1)] * P
    for _ in range(200):
        w = [sum(M[i][j] * v[j] for j in range(P)) for i in range(P)]
        if all(w[i] > v[i] for i in range(P)):
            return True, v
        total = sum(w)
        if total == 0:
            break
        v = [Fraction(x / total).limit_denominator(10**6) for x in w]
        if min(v) <= 0:
            break
    return False, None


# ---------------------------------------------------------------- the nested slot encoding
#
# The encoding behind bases 6, 7 and 8 (density.md, "A better encoding"), written again from its
# definition. A level-1 value is x^z; a level-h value is x^E·u + y, in digit order x | E | u | y:
#   x  a new integer >= 2 of its piece that is not a perfect power,
#   z  a new integer >= cap + 9 of its piece, E a value of level h − 1,
#   u  nothing, or a new integer >= 2 of the next piece that x does not divide,
#   y  nothing, or a new nonzero integer of the next piece, or ± a value of level <= h − 2.
# "New" is per start phase: not made by a shorter piece from the same phase. By the decoding
# lemma different layouts have different values, so counting layouts counts values.

def slot_tables(base: int, pattern, max_len: int, cap: int = 64) -> dict:
    """Per piece (h, L): the sets x and u, and the counts y and z (see above)."""
    pattern = tuple(pattern)
    P = len(pattern)
    V = Values(base, cap)
    T = {"P": P, "x": {}, "u": {}, "y": {}, "z": {}}
    for h in range(P):
        seen_pos, seen_nz = set(), set()
        for L in range(1, max_len + 1):
            ints = {v.numerator for v in V(tuple(pattern[(h + i) % P] for i in range(L))) if v.denominator == 1}
            pos = {v for v in ints if v >= 1} - seen_pos
            nz = {v for v in ints if v != 0} - seen_nz
            seen_pos |= pos
            seen_nz |= nz
            T["u"][h, L] = sorted(v for v in pos if v >= 2)
            T["x"][h, L] = [v for v in T["u"][h, L] if not perfect_power(v)]
            T["y"][h, L] = len(nz)
            T["z"][h, L] = sum(1 for v in pos if v >= cap + 9)
    return T


def good_pairs(xs: list, us: list) -> int:
    """The number of pairs (x, u) with x not dividing u, by trying every pair: with numpy's
    uint64 when every value fits, in plain Python integers otherwise (caps above 64; slow)."""
    import numpy as np
    if not xs or not us:
        return 0
    if max(us) >> 64 or max(xs) >> 64:
        return sum(1 for x in xs for u in us if u % x)
    ua = np.array(us, dtype=np.uint64)
    bad = 0
    step = max(1, 20_000_000 // len(us))
    for i in range(0, len(xs), step):
        xa = np.array(xs[i:i + step], dtype=np.uint64)
        bad += int(np.count_nonzero(ua[None, :] % xa[:, None] == 0))
    return len(xs) * len(us) - bad


def nested_certificate(base: int, pattern, max_len: int, cap: int = 64, max_level: int = 30,
                       verbose: bool = False) -> dict:
    """The exact check for the nested slot encoding: the level at which the one-level map has a
    positive rational vector v with A v > v while the level below has no zero count. Returns
    {'proved', 'level', 'radii'} (radii: the float spectral radius of the map at each level)."""
    import numpy as np
    T = slot_tables(base, pattern, max_len, cap)
    P = T["P"]
    z = Fraction(1, base)
    lens = range(1, max_len + 1)
    # an x piece from phase h, then (after E, which ends at phase g) an optional u piece
    terms = []
    for h in range(P):
        for L1 in lens:
            nx = len(T["x"][h, L1])
            if not nx:
                continue
            for g in range(P):
                terms.append((h, L1, g, 0, nx * z**L1))
                for L2 in lens:
                    w = good_pairs(T["x"][h, L1], T["u"][g, L2])
                    if w:
                        terms.append((h, L1, g, L2, w * z ** (L1 + L2)))
        if verbose:
            print(f"  x-u pairs from phase {h} counted", flush=True)
    zero = lambda: [[Fraction(0)] * P for _ in range(P)]
    My, G1 = zero(), zero()
    for (g, L), n in T["y"].items():
        My[g][(g + L) % P] += n * z**L
    for (h, L1), xs in T["x"].items():
        for L in lens:
            n = T["z"][(h + L1) % P, L]
            if xs and n:
                G1[h][(h + L1 + L) % P] += len(xs) * n * z ** (L1 + L)
    G = [None, G1]
    lower = zero()  # the sum of the levels <= h − 2
    radii = []
    for level in range(2, max_level + 1):
        if level >= 3:
            lower = [[lower[i][j] + G[level - 2][i][j] for j in range(P)] for i in range(P)]
        R = [[(1 if i == j else 0) + My[i][j] + 2 * lower[i][j] for j in range(P)] for i in range(P)]
        # the map on vectors indexed (start phase h, end phase e): new[h, e] += f · old[h2, g] · R[g2][e]
        A = [[Fraction(0)] * (P * P) for _ in range(P * P)]
        for h, L1, g, L2, f in terms:
            h2, g2 = (h + L1) % P, (g + L2) % P
            for e in range(P):
                if R[g2][e]:
                    A[h * P + e][h2 * P + g] += f * R[g2][e]
        Af = np.array([[float(q) for q in row] for row in A])
        w, vecs = np.linalg.eig(Af)
        k = int(np.argmax(abs(w)))
        radii.append(float(abs(w[k])))
        vec = np.real(vecs[:, k])
        vec = vec if vec.sum() > 0 else -vec
        if min(vec) > 0 and all(q > 0 for row in G[level - 1] for q in row):
            v = [Fraction(float(x)).limit_denominator(10**9) for x in vec]
            if all(sum(A[i][j] * v[j] for j in range(P * P)) > v[i] for i in range(P * P)):
                return {"proved": True, "level": level, "radii": radii}
        prev = G[level - 1]
        new = zero()
        for h, L1, g, L2, f in terms:
            xv = prev[(h + L1) % P][g]
            if xv:
                for e in range(P):
                    new[h][e] += f * xv * R[(g + L2) % P][e]
        G.append(new)
    return {"proved": False, "level": max_level, "radii": radii}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("base", type=int)
    ap.add_argument("pattern", help="the repeated digits, e.g. 234")
    ap.add_argument("max_len", type=int, help="pieces of up to this many digits")
    ap.add_argument("--cap", type=int, default=64, help="bits kept in numerators and denominators (default 64)")
    ap.add_argument("--compare", action="store_true", help="print the set sizes and exact counts of every piece")
    ap.add_argument("--nested", action="store_true", help="the nested slot encoding instead of Brand's towers")
    args = ap.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    pattern = tuple(int(c, 36) for c in args.pattern)
    t0 = time.perf_counter()
    if args.nested:
        r = nested_certificate(args.base, pattern, args.max_len, args.cap, verbose=True)
        print(f"base {args.base}, pattern {args.pattern}, pieces up to {args.max_len} digits, cap {args.cap}, nested: "
              + (f"lemma PROVED at level {r['level']}" if r["proved"] else "not proved"))
        print("  spectral radius by level (from 2): " + ", ".join(f"{x:.3f}" for x in r["radii"]))
        print(f"[{time.perf_counter() - t0:.0f}s]")
        return 0
    stats = piece_stats(args.base, pattern, args.max_len, args.cap, verbose=args.compare)
    Q = [[s["x"] for s in row] for row in stats]
    print(f"base {args.base}, pattern {args.pattern}, pieces up to {args.max_len} digits, cap {args.cap}: "
          f"new radical-free values per length, by phase")
    for h, row in enumerate(Q):
        print(f"  phase {h}: {row}")
    ok, v = towers_certificate(args.base, Q)
    if ok:
        print(f"Brand's towers: lemma PROVED (M v > v with v = {[str(x) for x in v]})")
    else:
        print("Brand's towers: not proved with these pieces (no vector found)")
    print(f"[{time.perf_counter() - t0:.0f}s]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
