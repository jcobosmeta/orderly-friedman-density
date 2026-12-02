"""Orderly Friedman numbers (A080035's rules) in any number base, and their density.
Write-up: notes/density.md.

Five tools:

1. `is_term(n, base)` and `--shares`: the share of D-digit numbers that are terms in base b.
   Same rules and cap as `friedman/orderly.py` (exact rationals, 64-bit numerators and
   denominators, |exponent| <= 64), with digits read in base b. In base 10 it agrees with the
   complete list; in other bases the cap makes the counts lower bounds.

2. `certificate(base, pattern, max_len)` and `--cert ... --encoding towers`: Brand's "infix" proof of density 1
   (M. Brand, "Friedman numbers have density 1", Discrete Appl. Math. 161 (2013); "On the
   density of nice Friedmans", arXiv:1310.2390), with its one base-dependent lemma tested
   by computer. Brand used a repeated digit; here any repeated digit pattern p. For a phase
   h (a start inside p) and a length L, Q[h][L] counts the radical-free integers >= 2 (not
   perfect powers) that the L digits of the pattern starting at phase h make, and that the
   shorter pieces from the same start don't. Cutting a long string of copies of p into pieces
   and taking one such value per piece gives tuples that form a prefix code; Brand's
   tower x1^x2^...^xc encodes them as distinct integers. Their number grows like lambda^n
   for n digits (`tuple_growth`), with lambda > b exactly when the matrix
       M[h][h'] = sum over L with h + L = h' (mod |p|) of Q[h][L] / b^L
   has spectral radius above 1. Then the lemma holds and base-b orderly Friedman numbers have
   density 1. The check is exact: a positive vector v with M v > v entrywise (Collatz-Wielandt).
   The counts are lower bounds (capped sets), so a pass is a proof; a fail proves nothing.

3. `formal_counts(n)` and `formal_growth()`: an upper bound on how many values any n-digit
   string can make, by counting expressions modulo identities that always hold (associativity
   of + and ×, x − y = x + (−y), x / y = x × y^−1, unary minus pushed out, (a^b)^c = a^(bc),
   1/a^b = a^−b). It grows like 20.02^n, so Brand's method can't work in base 21 or more
   (Brand's own bound was 28).

4. `slot_certificate` and `nested_certificate` (`--cert`, the default): a stronger encoding
   than Brand's towers, x^E·u + y with every integer a piece makes (below).

5. `suffixes(prefix_len, tail_len)` and `--suffixes`: digit strings s such that every
   base-10 number ending in s is a term, as x × 10^len(s) + s (none found so far).

Usage:
  python -m friedman.orderly_base --shares 2 --digits 2-12      terms per digit length, base 2
  python -m friedman.orderly_base --cert 5 234 --max-len 6 --encoding towers   base 5, Brand's towers
  python -m friedman.orderly_base --cert 6 345 --max-len 8 --cap 256 --encoding towers   (~50 min)
  python -m friedman.orderly_base --cert 7 3456                  base 7, slots (~30 s)
  python -m friedman.orderly_base --cert 8 357 --max-len 7       base 8, nested sums (~4 min)
  python -m friedman.orderly_base --formal                       the 20.02^n upper bound
  python -m friedman.orderly_base --suffixes 3 5                 base-10 suffixes 3 + 5 digits (~4.5 CPU-h)
"""

from __future__ import annotations

import argparse
import sys
import time
from fractions import Fraction

from . import orderly
from .orderly import _combine, _div, _rational_root
from .tower import iroot

_memo: dict[tuple, frozenset] = {}


def set_cap(bits: int) -> None:
    """Cap on numerators and denominators (default 64, as orderly.py), and on |exponent|."""
    orderly.CAP_BITS = orderly.MAX_EXP = bits


def memo_len(base: int) -> int:
    """Value sets of strings up to this length are kept (all of them together stay small)."""
    L = 1
    while base ** (L + 1) <= 20000:
        L += 1
    return L


def digits_of(n: int, base: int) -> tuple:
    out = []
    while n:
        n, r = divmod(n, base)
        out.append(r)
    return tuple(reversed(out)) or (0,)


def chunk_value(dig: tuple, base: int):
    """The digits read as one number, or None for a leading zero."""
    if len(dig) > 1 and dig[0] == 0:
        return None
    v = 0
    for d in dig:
        v = v * base + d
    return v


def values(dig: tuple, base: int) -> frozenset:
    """Every value the digits make in order (as orderly.values, in base `base`)."""
    key = (base, orderly.CAP_BITS, dig)
    got = _memo.get(key)
    if got is not None:
        return got
    out = set()
    c = chunk_value(dig, base)
    if c is not None:
        out.add(c)
    for i in range(1, len(dig)):
        _combine(values(dig[:i], base), values(dig[i:], base), out)
    out |= {-v for v in out}
    res = frozenset(out)
    if len(dig) <= memo_len(base):
        _memo[key] = res
    return res


def is_term(n: int, base: int = 10) -> bool:
    """Does n equal an expression of its own base-b digits in order, with an operation?"""
    s = digits_of(n, base)
    for i in range(1, len(s)):
        L, R = values(s[:i], base), values(s[i:], base)
        for a in L:  # n = a + b, a × b, a / b
            if n - a in R:
                return True
            if a != 0 and (_div(n, a) in R or _div(a, n) in R):
                return True
        for b in R:  # n = a ^ b: a = ±n^(1/b)
            if type(b) is int and 1 <= abs(b) <= orderly.MAX_EXP:
                r = _rational_root(n if b > 0 else Fraction(1, n), abs(b))
                if r is not None and r in L:
                    return True
    return False


def terms_with_digits(base: int, D: int) -> list[int]:
    """Every D-digit term in base b (lower bound outside base 10: capped sets)."""
    return [n for n in range(base ** (D - 1), base**D) if is_term(n, base)]


# ---------------------------------------------------------------- Brand's lemma, tested

_PRIMES = [p for p in range(2, 1100) if all(p % q for q in range(2, int(p**0.5) + 1))]


def radical_free(v: int) -> bool:
    """v >= 2 and not a perfect power (OEIS A007916)."""
    if v < 2:
        return False
    for k in _PRIMES:
        if k > v.bit_length():
            break
        r = iroot(v, k)
        if r**k == v:
            return False
    return True


def piece_counts(base: int, pattern: tuple, max_len: int) -> list[list[int]]:
    """Q[h][L] for phases h of the pattern and lengths 1..max_len (Q[h][0] = 0): radical-free
    values of the L pattern digits from phase h, new at that length for that start."""
    P = len(pattern)
    Q = []
    for h in range(P):
        seen: set = set()
        row = [0]
        for L in range(1, max_len + 1):
            dig = tuple(pattern[(h + i) % P] for i in range(L))
            ints = {v for v in values(dig, base) if type(v) is int and v >= 2} - seen
            seen |= ints
            row.append(sum(1 for v in ints if radical_free(v)))
        Q.append(row)
    return Q


def lemma_matrix(base: int, Q: list[list[int]]) -> list[list[Fraction]]:
    P = len(Q)
    M = [[Fraction(0)] * P for _ in range(P)]
    for h in range(P):
        for L in range(1, len(Q[h])):
            M[h][(h + L) % P] += Fraction(Q[h][L], base**L)
    return M


def spectral_radius(M) -> float:
    import numpy as np
    return float(max(abs(np.linalg.eigvals(np.array(M, dtype=float)))))


def exceeds_one(M) -> bool:
    """Exact proof that the spectral radius of the nonnegative matrix M is above 1: a positive
    rational v (the rounded Perron vector, or all ones) with (M v)_i > v_i for every i."""
    import numpy as np
    P = len(M)
    cands = [[Fraction(1)] * P]
    w, V = np.linalg.eig(np.array(M, dtype=float))
    k = int(np.argmax(abs(w)))
    vec = np.real(V[:, k])
    vec = vec if vec.sum() > 0 else -vec
    if all(x > 0 for x in vec):
        cands.append([Fraction(float(x)).limit_denominator(10**9) for x in vec])
    for v in cands:
        if all(sum(M[i][j] * v[j] for j in range(P)) > v[i] for i in range(P)):
            return True
    return False


def tuple_growth(Q: list[list[int]]) -> float:
    """Growth per digit of the number of tuples: the x with spectral radius of M(1/x) = 1
    (M built with x in place of the base). The lemma holds in base b exactly when this is > b."""
    lo, hi = 1.0, 64.0
    for _ in range(60):
        mid = (lo + hi) / 2
        P = len(Q)
        M = [[0.0] * P for _ in range(P)]
        for h in range(P):
            for L in range(1, len(Q[h])):
                M[h][(h + L) % P] += Q[h][L] / mid**L
        if spectral_radius(M) > 1:
            lo = mid
        else:
            hi = mid
    return lo


def certificate(base: int, pattern, max_len: int) -> dict:
    """Brand's lemma for base b with a repeated digit pattern (see the module docstring)."""
    pattern = tuple(pattern)
    Q = piece_counts(base, pattern, max_len)
    M = lemma_matrix(base, Q)
    return {"base": base, "pattern": pattern, "max_len": max_len, "Q": Q,
            "rho": spectral_radius(M), "growth": tuple_growth(Q), "proved": exceeds_one(M)}


# ---------------------------------------------------------------- the slot encoding
#
# Brand's towers x1^x2^... use one radical-free value per piece. The slot encoding also uses
# every integer a piece makes: an encoded value is either a terminal z (one piece, any
# positive integer) or
#         x ^ E × u + y        written in digit order  x | E's digits | u | y,
# where x is a radical-free piece value, E is itself an encoded value, and the slots u (a
# piece value >= 2 that x doesn't divide) and y (a nonzero piece value) are optional. Every
# piece value is new for its start (not made by a shorter piece from the same start), so
# values tell where pieces end. Decoding lemma (notes/density.md): with all piece
# values below 2^B (B = the cap), x^E·u + y determines x, E, u and y once E >= 2^(B+9)
# (Matveev's bound for linear forms in three logarithms). The innermost level is x^z with a
# piece z >= B + 9 and no slots; every level above has E >= 2^(B+9). `slot_certificate`
# counts every layout (a quick estimate); `nested_certificate` counts only these, and also
# lets y be any encoded value with fewer levels than E: that is the proof.

def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in _PRIMES[:12]:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _PRIMES[:12]:  # deterministic below 3.3·10^24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho_factor(n: int) -> int:
    """A nontrivial factor of the composite n (Pollard–Brent)."""
    import math
    import random
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 128
        g = r = q = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if g != n:
            return g


def factor(n: int) -> dict:
    """Prime factorization of n >= 1 as {p: e}."""
    out: dict = {}
    for p in _PRIMES[:60]:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if _is_prime(m):
            out[m] = out.get(m, 0) + 1
        else:
            f = _rho_factor(m)
            stack += [f, m // f]
    return out


def divisors(n: int) -> list[int]:
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return ds


def slot_sets(base: int, pattern, max_len: int) -> dict:
    """For each start h of the pattern and length L <= max_len, the new values of that piece:
    "x" radical-free (set), "u" integers >= 2 (set), "y" nonzero integers (count),
    "z" positive integers (count). New = not made by a shorter piece from the same start."""
    pattern = tuple(pattern)
    P = len(pattern)
    zmin = orderly.CAP_BITS + 9  # level-1 exponents: z >= B + 9 (decoding lemma)
    out = {"x": {}, "u": {}, "y": {}, "z": {}}
    for h in range(P):
        seen_pos: set = set()
        seen_y: set = set()
        for L in range(1, max_len + 1):
            ints = {v for v in values(tuple(pattern[(h + i) % P] for i in range(L)), base) if type(v) is int}
            pos = {v for v in ints if v >= 1} - seen_pos
            nz = {v for v in ints if v != 0} - seen_y
            seen_pos |= pos
            seen_y |= nz
            out["u"][h, L] = {v for v in pos if v >= 2}
            out["x"][h, L] = {v for v in out["u"][h, L] if radical_free(v)}
            out["y"][h, L] = len(nz)
            out["z"][h, L] = len(pos)
            out.setdefault("zbig", {})[h, L] = sum(1 for v in pos if v >= zmin)
    return out


def xu_pairs(S: dict) -> dict:
    """W[(h, L1), (g, L2)] = number of pairs (x, u), x from piece (h, L1), u from piece (g, L2),
    with x not dividing u: |X|·|U| minus the pairs where x divides u (counted exactly)."""
    where: dict = {}
    for key, xs in S["x"].items():
        for x in xs:
            where.setdefault(x, []).append(key)
    W = {}
    for ukey, us in S["u"].items():
        bad: dict = {}
        for u in us:
            for d in divisors(u):
                for xkey in where.get(d, ()):
                    bad[xkey] = bad.get(xkey, 0) + 1
        for xkey, xs in S["x"].items():
            W[xkey, ukey] = len(xs) * len(us) - bad.get(xkey, 0)
    return W


def slot_operator(base: int, P: int, S: dict, W: dict, z=None) -> list[list]:
    """The linear map X -> (x-piece, then X, then optional u, then optional y) on P×P matrices
    of generating functions, at z (default 1/base, exact), as a P²×P² matrix indexed (h, e).
    The encoded values grow like λ^n with λ > base exactly when its spectral radius is > 1."""
    z = Fraction(1, base) if z is None else z
    lens = sorted({L for (_, L) in S["x"]})
    one = 1 if isinstance(z, float) else Fraction(1)
    Ny = [[one if g == e else 0 * one for e in range(P)] for g in range(P)]  # I + M_Y
    for (g, L), cnt in S["y"].items():
        Ny[g][(g + L) % P] += cnt * z**L
    A = [[0 * one] * (P * P) for _ in range(P * P)]
    for h in range(P):
        for L1 in lens:
            nx = len(S["x"][h, L1])
            if not nx:
                continue
            h2 = (h + L1) % P
            for g in range(P):
                # no u slot, or a u piece of length L2 from g
                tails = [(0, nx)] + [(L2, W[(h, L1), (g, L2)]) for L2 in lens]
                for L2, w in tails:
                    if not w:
                        continue
                    f = w * z ** (L1 + L2)
                    g2 = (g + L2) % P
                    for e in range(P):
                        if Ny[g2][e]:
                            A[h * P + e][h2 * P + g] += f * Ny[g2][e]
    return A


def _xu_terms(P: int, S: dict, W: dict, z):
    """(h, L1, g, L2, weight·z^(L1+L2)) for an x piece at h and an optional u piece at g."""
    lens = sorted({L for (_, L) in S["x"]})
    out = []
    for h in range(P):
        for L1 in lens:
            nx = len(S["x"][h, L1])
            if not nx:
                continue
            for g in range(P):
                for L2, w in [(0, nx)] + [(L2, W[(h, L1), (g, L2)]) for L2 in lens]:
                    if w:
                        out.append((h, L1, g, L2, w * z ** (L1 + L2)))
    return out


def _floor(q: Fraction, den: int = 10**18) -> Fraction:
    return Fraction(q.numerator * den // q.denominator, den)


def nested_certificate(base: int, pattern, max_len: int, max_height: int = 40,
                       S: dict | None = None, W: dict | None = None, y_lag1: bool = False) -> dict:
    """The slot encoding with nested sums: the y slot may also hold ± any encoded value with
    fewer levels than the exponent E (density.md: values of h levels lie strictly between
    those of h − 1 and h + 1 levels). With G_h the P×P counts (generating functions at z = 1/b)
    of h-level values,
        G_1 = x-piece · (piece >= B + 9),   G_h = op(G_{h−1}) with y-factor R_h = I + M_y + 2·Σ_{j<=h−2} G_j,
    and once op with R_h has spectral radius > 1, G_h grows without end, so λ > b. Exact: every
    G_h is rounded down (all terms are nonnegative, so the bound only weakens)."""
    pattern = tuple(pattern)
    P = len(pattern)
    if S is None:
        S = slot_sets(base, pattern, max_len)
    if W is None:
        W = xu_pairs(S)
    z = Fraction(1, base)
    terms = _xu_terms(P, S, W, z)
    zero = [[Fraction(0)] * P for _ in range(P)]
    My = [row[:] for row in zero]
    for (g, L), cnt in S["y"].items():
        My[g][(g + L) % P] += cnt * z**L
    G1 = [row[:] for row in zero]  # x^z, z a piece value >= B + 9
    for (h, L1), xs in S["x"].items():
        for (g, L), cnt in S["zbig"].items():
            if g == (h + L1) % P and len(xs) and cnt:
                G1[h][(g + L) % P] += len(xs) * cnt * z ** (L1 + L)
    if S.get("zslot"):
        # level 1 with slots: x^z·u + y with z a single piece value >= 2^80 (Matveev's bound holds
        # for E = z), above the slot-free x^z (z < 2^68) and below level 2 (orderly_big)
        Z = [row[:] for row in zero]
        for (g, L), cnt in S["zslot"].items():
            Z[g][(g + L) % P] += cnt * z**L
        R1 = [[(1 if i == j else 0) + My[i][j] for j in range(P)] for i in range(P)]
        for h, L1, g, L2, f in terms:
            zv = Z[(h + L1) % P][g]
            if zv:
                for e in range(P):
                    if R1[(g + L2) % P][e]:
                        G1[h][e] += f * zv * R1[(g + L2) % P][e]
    G = [None, [[_floor(q) for q in row] for row in G1]]
    Ssum = [row[:] for row in zero]  # Σ_{j <= h−2} G_j
    history = []
    for hgt in range(2, max_height + 1):
        lag = 1 if y_lag1 else 2  # y ranges over levels <= hgt − lag
        if hgt - lag >= 1:
            Ssum = [[Ssum[i][j] + G[hgt - lag][i][j] for j in range(P)] for i in range(P)]
        R = [[(1 if i == j else 0) + My[i][j] + 2 * Ssum[i][j] for j in range(P)] for i in range(P)]
        A = [[Fraction(0)] * (P * P) for _ in range(P * P)]
        for h, L1, g, L2, f in terms:
            h2, g2 = (h + L1) % P, (g + L2) % P
            for e in range(P):
                if R[g2][e]:
                    A[h * P + e][h2 * P + g] += f * R[g2][e]
        rho = spectral_radius(A)
        history.append((hgt, rho))
        if exceeds_one(A) and all(q > 0 for row in G[hgt - 1] for q in row):
            return {"base": base, "pattern": pattern, "max_len": max_len, "proved": True,
                    "height": hgt, "rho": rho, "history": history}
        Gh = [row[:] for row in zero]
        X = G[hgt - 1]
        for h, L1, g, L2, f in terms:
            xv = X[(h + L1) % P][g]
            if xv:
                for e in range(P):
                    if R[(g + L2) % P][e]:
                        Gh[h][e] += f * xv * R[(g + L2) % P][e]
        G.append([[_floor(q) for q in row] for row in Gh])
        if rho < 1 and hgt > 6 and abs(history[-1][1] - history[-2][1]) < 1e-9:
            break  # settled below 1
    return {"base": base, "pattern": pattern, "max_len": max_len, "proved": False,
            "height": hgt, "rho": rho, "history": history}


def nested_radius(P: int, S: dict, W: dict, z: float, max_height: int = 300, y_lag1: bool = False) -> float:
    """nested_certificate's limiting spectral radius in floats, at any z (not only 1/base)."""
    import numpy as np
    terms = _xu_terms(P, S, W, z)
    My = np.zeros((P, P))
    for (g, L), cnt in S["y"].items():
        My[g, (g + L) % P] += cnt * z**L
    G1 = np.zeros((P, P))
    for (h, L1), xs in S["x"].items():
        for (g, L), cnt in S["zbig"].items():
            if g == (h + L1) % P and len(xs) and cnt:
                G1[h, (g + L) % P] += len(xs) * cnt * z ** (L1 + L)
    if S.get("zslot"):
        Z = np.zeros((P, P))
        for (g, L), cnt in S["zslot"].items():
            Z[g, (g + L) % P] += cnt * z**L
        R1 = np.eye(P) + My
        for h, L1, g, L2, f in terms:
            G1[h, :] += f * Z[(h + L1) % P, g] * R1[(g + L2) % P, :]
    G = [None, G1]
    Ssum = np.zeros((P, P))
    rho = 0.0
    for hgt in range(2, max_height + 1):
        lag = 1 if y_lag1 else 2
        if hgt - lag >= 1:
            Ssum = Ssum + G[hgt - lag]
        R = np.eye(P) + My + 2 * Ssum
        A = np.zeros((P * P, P * P))
        Gh = np.zeros((P, P))
        for h, L1, g, L2, f in terms:
            h2, g2 = (h + L1) % P, (g + L2) % P
            A[h * P:(h + 1) * P, h2 * P + g] += f * R[g2, :]
            Gh[h, :] += f * G[hgt - 1][h2, g] * R[g2, :]
        new = float(max(abs(np.linalg.eigvals(A))))
        G.append(Gh)
        if new > 1 or (hgt > 6 and abs(new - rho) < 1e-9):
            return new
        rho = new
    return rho


def nested_growth(P: int, S: dict, W: dict, max_height: int = 300, y_lag1: bool = False) -> float:
    """λ*: the growth per digit of the nested encoding, the x with nested_radius(1/x) = 1. The
    lemma holds in base b when λ* > b (nested_certificate checks it exactly)."""
    lo, hi = 2.0, 40.0
    for _ in range(40):
        mid = (lo + hi) / 2
        if nested_radius(P, S, W, 1.0 / mid, max_height, y_lag1) > 1:
            lo = mid
        else:
            hi = mid
    return lo


def slot_growth(base: int, P: int, S: dict, W: dict) -> float:
    """λ: the x with spectral radius of the operator at z = 1/x equal to 1."""
    lo, hi = 1.0, 64.0
    for _ in range(50):
        mid = (lo + hi) / 2
        if spectral_radius(slot_operator(base, P, S, W, 1.0 / mid)) > 1:
            lo = mid
        else:
            hi = mid
    return lo


def slot_certificate(base: int, pattern, max_len: int) -> dict:
    """Brand's lemma with the slot encoding; "proved" is exact (Collatz–Wielandt)."""
    pattern = tuple(pattern)
    S = slot_sets(base, pattern, max_len)
    W = xu_pairs(S)
    A = slot_operator(base, len(pattern), S, W)
    return {"base": base, "pattern": pattern, "max_len": max_len, "rho": spectral_radius(A),
            "growth": slot_growth(base, len(pattern), S, W), "proved": exceeds_one(A),
            "counts": {k: {key: (len(v) if isinstance(v, set) else v) for key, v in S[k].items()}
                       for k in S}}


# ---------------------------------------------------------------- suffixes (base 10)

def power_prefixes(prefix_len: int, L: int) -> list[str]:
    """Strings of prefix_len digits (leading zeros allowed) that make 10^L or 10^−L."""
    t, inv = 10**L, Fraction(1, 10**L)
    out = []
    for i in range(10**prefix_len):
        p = str(i).zfill(prefix_len)
        V = orderly.values(p)
        if t in V or inv in V:
            out.append(p)
    return out


def suffixes(prefix_len: int, tail_len: int, prefixes=None, checkpoint=None) -> list[str]:
    """Base-10 suffixes s = p.t (p of prefix_len digits making 10^len(s), t of tail_len digits
    making int(s)): then x.s = x × 10^len(s) + s, so every number ending in s is a term.
    Exact (orderly_fast.ex_in, cap 64). Prefix 3, tail 5 is 12 prefixes of ~20 min each; with
    a checkpoint path, each finished prefix is appended as a JSON line and skipped on a rerun."""
    import json
    from pathlib import Path
    from .orderly_fast import ex_in
    L = prefix_len + tail_len
    done = {}
    if checkpoint and Path(checkpoint).exists():
        with open(checkpoint, encoding="utf-8") as f:
            for line in f:
                r = json.loads(line)
                done[r["prefix"]] = r["found"]
    found = []
    for p in power_prefixes(prefix_len, L) if prefixes is None else prefixes:
        if p in done:
            found += done[p]
            continue
        base, hits = int(p) * 10**tail_len, []
        for v in range(10**tail_len):
            if ex_in(str(v).zfill(tail_len), base + v):
                hits.append(p + str(v).zfill(tail_len))
        found += hits
        if checkpoint:
            Path(checkpoint).parent.mkdir(parents=True, exist_ok=True)
            with open(checkpoint, "a", encoding="utf-8") as f:
                f.write(json.dumps({"prefix": p, "tail_len": tail_len, "found": hits}) + "\n")
    return found


# ---------------------------------------------------------------- formal upper bound

def formal_counts(n: int, division_free: bool = False) -> list[int]:
    """A[k], k = 0..n: expression classes over k digits in order, up to sign, modulo the
    identities in the module docstring. Every value of a k-digit string is ± the value of one
    of them, so a string makes at most 2·A[k] values.

    Classes: a chunk (one per length); a sum of >= 2 non-sum terms with signs (the first fixed);
    a product of >= 2 non-product factors, each to the power ±1 except the first, and a power
    factor only to +1 (its inverse is a power with the exponent negated); a power a^e with a
    not itself a power (up to sign) and e any class with a sign.

    division_free: no division and only positive exponents, so every value is an integer
    (factors to the power +1 only, exponents without a sign). Grows like 13.9^n."""
    N = n

    def mul(a, b):
        c = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j in range(N + 1 - i):
                    c[i + j] += x * b[j]
        return c

    def add(*xs):
        return [sum(t) for t in zip(*xs)]

    def sc(k, a):
        return [k * x for x in a]

    def geo(u):  # 1/(1 − u), u[0] = 0
        r = [1] + [0] * N
        p = [1] + [0] * N
        for _ in range(N):
            p = mul(p, u)
            r = add(r, p)
        return r

    C = [0] + [1] * N
    S = P = W = [0] * (N + 1)
    for _ in range(N + 1):  # each pass fixes one more coefficient
        A = add(C, S, P, W)
        T = add(C, P, W)
        B = add(C, S, P)
        S = mul(mul(T, sc(2, T)), geo(sc(2, T)))
        if division_free:
            U = add(C, S, W)
            P = mul(mul(U, U), geo(U))
            W = mul(B, A)
        else:
            P = mul(mul(add(C, S, W), add(sc(2, C), sc(2, S), W)), geo(add(sc(2, C), sc(2, S), W)))
            W = mul(B, sc(2, A))
    return add(C, S, P, W)


def formal_growth(dps: int = 30, division_free: bool = False) -> float:
    """lim A[n]^(1/n): 1/x at the singular point of the system behind formal_counts
    (20.02, or 13.90 division-free)."""
    from mpmath import det, eye, findroot, matrix, mp, mpf
    mp.dps = dps

    def F(S, P, W, x):
        C = x / (1 - x)
        T = C + P + W
        if division_free:
            U = C + S + W
            return [2 * T * T / (1 - 2 * T), U * U / (1 - U), (C + S + P) * (C + S + P + W)]
        U = 2 * C + 2 * S + W
        return [2 * T * T / (1 - 2 * T), (C + S + W) * U / (1 - U), 2 * (C + S + P) * (C + S + P + W)]

    def eqs(S, P, W, x):
        f, h = F(S, P, W, x), mpf(10) ** (-dps // 2)
        J = matrix(3, 3)
        for k in range(3):
            a = [S, P, W]
            a[k] += h
            g = F(*a, x)
            for i in range(3):
                J[i, k] = (g[i] - f[i]) / h
        return [f[0] - S, f[1] - P, f[2] - W, det(eye(3) - J)]

    x0, S, P, W = mpf(1) / (14.2 if division_free else 20.2), mpf(0), mpf(0), mpf(0)
    for _ in range(5000):
        S, P, W = F(S, P, W, x0)
    r = findroot(eqs, (S, P, W, x0))
    return float(1 / r[3])


# ---------------------------------------------------------------- command line

def _digit_range(s: str) -> range:
    a, _, b = s.partition("-")
    return range(int(a), int(b or a) + 1)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--shares", type=int, metavar="BASE", help="terms per digit length in this base")
    ap.add_argument("--digits", default="2-6", help="digit lengths for --shares, e.g. 2-10")
    ap.add_argument("--cert", nargs=2, metavar=("BASE", "PATTERN"),
                    help="test Brand's lemma: base and a digit pattern such as 234 (digits < 10)")
    ap.add_argument("--max-len", type=int, default=6, help="longest piece for --cert")
    ap.add_argument("--encoding", choices=("towers", "slots", "nested"), default="nested",
                    help="for --cert: Brand's towers, the x^E·u + y slots, or slots with nested sums "
                         "(default, the strongest)")
    ap.add_argument("--suffixes", nargs=2, type=int, metavar=("PREFIX_LEN", "TAIL_LEN"),
                    help="search base-10 suffixes s = prefix.tail (prefix makes 10^len(s), tail makes s)")
    ap.add_argument("--cap", type=int, default=64, help="value cap in bits (default 64)")
    ap.add_argument("--formal", action="store_true", help="the formal upper bound and its growth")
    args = ap.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    set_cap(args.cap)
    if args.shares:
        b = args.shares
        for D in _digit_range(args.digits):
            t = time.perf_counter()
            n = len(terms_with_digits(b, D))
            total = (b - 1) * b ** (D - 1)
            print(f"base {b}, {D} digits: {n} terms of {total:,} ({100 * n / total:.3f}%)"
                  f"  [{time.perf_counter() - t:.0f}s]", flush=True)
    if args.cert:
        b, pat = int(args.cert[0]), [int(c) for c in args.cert[1]]
        t = time.perf_counter()
        head = f"base {b}, pattern {args.cert[1]}, pieces up to {args.max_len} digits, {args.encoding}: "
        if args.encoding == "towers":
            r = certificate(b, pat, args.max_len)
            print(head + f"spectral radius {r['rho']:.4f}, {r['growth']:.3f} tuples per digit "
                  f"(needs > {b}), lemma {'PROVED' if r['proved'] else 'not shown'}"
                  f"  [{time.perf_counter() - t:.0f}s]")
            for h, row in enumerate(r["Q"]):
                print(f"  phase {h}: new radical-free values by length {row[1:]}")
        elif args.encoding == "slots":
            r = slot_certificate(b, pat, args.max_len)
            print(head + f"spectral radius {r['rho']:.4f}, growth {r['growth']:.3f} per digit "
                  f"(needs > {b}; counts every layout, an estimate)  [{time.perf_counter() - t:.0f}s]")
        else:
            r = nested_certificate(b, pat, args.max_len)
            hist = ", ".join(f"{x:.3f}" for _, x in r["history"])
            print(head + f"lemma {'PROVED at level ' + str(r['height']) if r['proved'] else 'not shown'}"
                  f"  [{time.perf_counter() - t:.0f}s]")
            print(f"  spectral radius by level (from 2): {hist}")
    if args.suffixes:
        a, b = args.suffixes
        t = time.perf_counter()
        pre = power_prefixes(a, a + b)
        print(f"prefixes of {a} digits making 10^{a + b}: {pre}", flush=True)
        from pathlib import Path
        ck = Path(__file__).resolve().parent.parent / "data" / "checkpoints" / f"orderly_suffixes_{a}_{b}.jsonl"
        found = suffixes(a, b, pre, checkpoint=ck)
        print(f"suffixes: {found or 'none'}  [{time.perf_counter() - t:.0f}s]")
    if args.formal:
        A = formal_counts(40)
        for k in (1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 40):
            print(f"  {k:2} digits: at most {2 * A[k]:,} values ({A[k] / A[k - 1]:.2f}x)")
        print(f"growth per digit: {formal_growth():.4f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
