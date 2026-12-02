"""Orderly Friedman numbers (OEIS A080035): N written with its own digits in order, using
+ − × / ^, brackets, unary minus and concatenation of original digits (not of results).
Example: 1285 = (1 + 2^8) × 5. The rules: paper/a080035_density.tex, Section 2.

Step 1, the reference checker: for a digit string s, values(s) is every exact rational that
s can make (a chunk, or values(left) op values(right) over every split, closed under unary
minus). N is a term if some split of its digits makes N with at least one operation. The
sets are capped (CAP_BITS, MAX_EXP) to stay finite; see `--cap` to test how much that matters.

Usage:
  python -m friedman.orderly --check 1285        does 1285 have an expression?
  python -m friedman.orderly --limit 1e5         every term up to the limit (compare with the 108)
  python -m friedman.orderly --afile results/oeis/a080035/a080035.txt   check the table's entries
"""

from __future__ import annotations

import argparse
import re
import sys
import time
from fractions import Fraction

from .tower import iroot

CAP_BITS = 64  # numerator and denominator of every value kept: at most this many bits
MAX_EXP = 64  # |b| in a^b (larger would overflow the cap anyway unless a = 0, ±1)
MEMO_LEN = 4  # value sets of strings up to this length are kept (shared by every N)
RATIONAL_EXP = False  # also a^(p/q) when the result is rational (--rational-exp; real roots only)

_memo: dict[str, frozenset] = {}


def _bits(v) -> int:
    if type(v) is int:
        return v.bit_length()
    return max(v.numerator.bit_length(), v.denominator.bit_length())


def _norm(v):
    return v.numerator if type(v) is Fraction and v.denominator == 1 else v


def _div(a, b):
    if type(a) is int and type(b) is int:
        return a // b if a % b == 0 else Fraction(a, b)
    return _norm(Fraction(a) / b)


def _pow(a, b: int):
    """a^b for an integer b, or None if undefined or past the cap."""
    if a == 0:
        return 0 if b > 0 else None
    if a == 1 or b == 0:
        return 1
    if a == -1:
        return -1 if b % 2 else 1
    if abs(b) > MAX_EXP or _bits(a) - 1 > CAP_BITS // abs(b):  # |a|^|b| >= 2^((bits-1)·|b|)
        return None
    r = a ** abs(b)
    return _norm(r if b > 0 else Fraction(1) / r)


def _pow_frac(a, b: Fraction):
    """a^(p/q) for q > 1, when it is rational (real root: a < 0 needs q odd), else None."""
    p, q = b.numerator, b.denominator
    if q > MAX_EXP or (a < 0 and q % 2 == 0):
        return None
    if a == 0:
        return 0 if p > 0 else None
    r = _rational_root(a, q)
    if r is None:
        return None
    return _pow(-r if a < 0 else r, p)


def _combine(A, B, out: set) -> None:
    """Add a op b for a in A, b in B (A, B closed under negation, so − and the signs of × / ^
    results come from the closure)."""
    cap = CAP_BITS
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
                v = _pow(a, b)
                if v is not None and _bits(v) <= cap:
                    out.add(v)
            elif RATIONAL_EXP:
                v = _pow_frac(a, b)
                if v is not None and _bits(v) <= cap:
                    out.add(v)


def _chunk(s: str) -> list:
    return [] if len(s) > 1 and s[0] == "0" else [int(s)]


def values(s: str) -> frozenset:
    """Every value the digits of s make in order (chunks, + − × / ^, brackets, unary minus)."""
    got = _memo.get(s)
    if got is not None:
        return got
    out = set(_chunk(s))
    for i in range(1, len(s)):
        _combine(values(s[:i]), values(s[i:]), out)
    out |= {-v for v in out}
    res = frozenset(out)
    if len(s) <= MEMO_LEN:
        _memo[s] = res
    return res


def _rational_root(v, k: int):
    """The rational r >= 0 with r^k = |v|, or None."""
    v = abs(v)
    p, q = (v, 1) if type(v) is int else (v.numerator, v.denominator)
    rp, rq = iroot(p, k), iroot(q, k)
    if rp**k == p and rq**k == q:
        return _norm(Fraction(rp, rq))
    return None


def is_term(n: int) -> bool:
    """Does n equal an expression of its own digits in order, with at least one operation?"""
    s = str(n)
    for i in range(1, len(s)):
        L, R = values(s[:i]), values(s[i:])
        for a in L:  # n = a + b, a × b, a / b  ->  b = n − a, n / a, a / n
            if n - a in R:
                return True
            if a != 0 and (_div(n, a) in R or _div(a, n) in R):
                return True
        for b in R:  # n = a ^ b with b an integer: a = ±(n^(1/b))
            if type(b) is int and 1 <= abs(b) <= MAX_EXP:
                r = _rational_root(n if b > 0 else Fraction(1, n), abs(b))
                if r is not None and r in L:  # then a = r works (L is closed under negation)
                    return True
            elif RATIONAL_EXP and type(b) is Fraction and 1 <= abs(b.numerator) <= MAX_EXP:
                # n = a^(p/q): a = n^(q/p) (or its negative when q is odd)
                r = _rational_root(n if b > 0 else Fraction(1, n), abs(b.numerator))
                a = None if r is None else _pow(r, b.denominator)
                if a is not None and any(c in L and _pow_frac(c, b) == n for c in (a, -a)):
                    return True
    return False


def terms(limit: int, verbose: bool = False) -> list[int]:
    out = []
    t0 = time.perf_counter()
    for n in range(10, limit + 1):
        if is_term(n):
            out.append(n)
        if verbose and n % 10000 == 0:
            print(f"  {n:,}: {len(out)} terms, {time.perf_counter() - t0:.0f}s, memo {len(_memo):,}",
                  file=sys.stderr, flush=True)
    return out


def read_afile(path: str) -> tuple[list[int], list[int]]:
    """(numbered terms, numbers marked ???) from the entry's table a080035.txt."""
    numbered, unsure = [], []
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.match(r"\s*(\d+|\?\?\?)\s+(\d+)\s*=", line)
            if m:
                (unsure if m[1] == "???" else numbered).append(int(m[2]))
    return numbered, unsure


def main(argv=None) -> int:
    global CAP_BITS, RATIONAL_EXP
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", type=int, help="test one number")
    ap.add_argument("--limit", type=float, help="every term up to this")
    ap.add_argument("--afile", help="check the entries of the OEIS table a080035.txt")
    ap.add_argument("--cap", type=int, default=CAP_BITS, help=f"value cap in bits (default {CAP_BITS})")
    ap.add_argument("--rational-exp", action="store_true",
                    help="also allow fractional exponents with a rational result, e.g. 4^(1/2)")
    args = ap.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    CAP_BITS = args.cap
    RATIONAL_EXP = args.rational_exp
    if args.check is not None:
        print(args.check, is_term(args.check))
    if args.limit:
        t = time.perf_counter()
        ts = terms(int(args.limit), verbose=True)
        print(f"{len(ts)} terms up to {int(args.limit):,} in {time.perf_counter() - t:.0f}s")
        print(", ".join(map(str, ts)))
    if args.afile:
        numbered, unsure = read_afile(args.afile)
        t = time.perf_counter()
        for label, ns in (("numbered", numbered), ("???", sorted(set(unsure)))):
            ok = [n for n in ns if len(str(n)) <= 8 and is_term(n)]
            skipped = sum(len(str(n)) > 8 for n in ns)
            bad = [n for n in ns if len(str(n)) <= 8 and n not in set(ok)]
            print(f"{label}: {len(ns)} listed, {len(ok)} confirmed, {len(bad)} not found"
                  + (f", {skipped} skipped (over 8 digits)" if skipped else "")
                  + f" [{time.perf_counter() - t:.0f}s]")
            if bad:
                print("  not found: " + ", ".join(map(str, bad)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
