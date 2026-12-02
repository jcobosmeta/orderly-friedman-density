"""Compiled value sets for A080035's rules in any base, and the density certificate built on them.
Write-up: notes/density.md ("A compiled engine").

`friedman/orderly_base.py` computes value sets in pure Python (exact Fractions, 64-bit cap), which
stops at about 7 digits. This module builds the same sets with numba:

- A value set is closed under negation, so only its nonnegative half is stored: two uint64
  arrays (numerator, denominator), reduced, denominator >= 1. The 64-bit cap (numerator and
  denominator below 2^64) is exactly what a uint64 holds.
- a op b for every split of the digits, as in `orderly._combine`: a + b, |a − b|, a·b, a/b, and
  a^e for integer exponents |e| <= 64 (0^e = 0 for e > 0, 1^e = 1). Products and sums use exact
  128-bit intermediates (two uint64), reduced by gcd before the cap test, so a result is kept
  exactly when Python's Fraction would keep it.
- Results go into an open-addressing hash set (no candidate buffer), grown as needed.
- `int_values` builds only the integers of a string (the top-level piece of a certificate needs
  nothing else), skipping pairs that can't give an integer.

On top of that, the pieces of `orderly_base.nested_certificate`: `slot_data` (the x, u, y, z
counts of each piece), `xu_bad` (pairs with x | u, by factoring every u: trial division,
Miller–Rabin, Pollard–Brent, all compiled), and `certificate`, checkpointed per piece in
data/checkpoints/orderly_engine/ so long runs resume.

Base 9 is not proved this way: with pattern 357 the radius is 0.543, 0.577, 0.603 for pieces up
to 8, 9, 10 digits (needs > 1), and each digit adds less (density.md).

Usage:
  python -m friedman.orderly_engine --cert 9 357 --max-len 8        base 9, pieces up to 8 digits (~1 min)
  python -m friedman.orderly_engine --cert 9 357 --max-len 9        (~5 min, 1 GB)
  python -m friedman.orderly_engine --cert 9 357 --max-len 10       (~34 min, 6.6 GB: 9-digit sets of ~55 million values)
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path

import numpy as np
from numba import njit, prange
from numba.cpython.unsafe.numbers import leading_zeros, trailing_zeros

U = np.uint64
ZERO = U(0)
ONE = U(1)
M32 = U(0xFFFFFFFF)
S32 = U(32)
S64 = U(64)
B32 = U(1) << U(32)
UMAX = U(0xFFFFFFFFFFFFFFFF)

CHECKPOINTS = Path(__file__).resolve().parent.parent / "data" / "checkpoints" / "orderly_engine"


# ---------------------------------------------------------------- 64/128-bit arithmetic
# Every constant is a uint64, so numba never mixes in int64 (which would give float64).

@njit(inline="always")
def _mul64(a, b):
    """a·b as (hi, lo)."""
    a0 = a & M32
    a1 = a >> S32
    b0 = b & M32
    b1 = b >> S32
    p00 = a0 * b0
    p01 = a0 * b1
    p10 = a1 * b0
    p11 = a1 * b1
    mid = (p00 >> S32) + (p01 & M32) + (p10 & M32)
    return p11 + (p01 >> S32) + (p10 >> S32) + (mid >> S32), (mid << S32) | (p00 & M32)


@njit(inline="always")
def _gcd(a, b):
    """Binary gcd of two uint64."""
    if a == ZERO:
        return b
    if b == ZERO:
        return a
    shift = trailing_zeros(a | b)
    a >>= trailing_zeros(a)
    while True:
        b >>= trailing_zeros(b)
        if a > b:
            a, b = b, a
        b -= a
        if b == ZERO:
            break
    return a << shift


@njit
def _divlu(u1, u0, v):
    """(q, r) with u1·2^64 + u0 = q·v + r, for u1 < v (so q < 2^64). Hacker's Delight divlu."""
    if u1 == ZERO:
        return u0 // v, u0 % v
    s = leading_zeros(v)
    if s != ZERO:
        v = v << s
        un32 = (u1 << s) | (u0 >> (S64 - s))
        un10 = u0 << s
    else:
        un32 = u1
        un10 = u0
    vn1 = v >> S32
    vn0 = v & M32
    un1 = un10 >> S32
    un0 = un10 & M32
    q1 = un32 // vn1
    rhat = un32 - q1 * vn1
    while q1 >= B32 or q1 * vn0 > B32 * rhat + un1:
        q1 -= ONE
        rhat += vn1
        if rhat >= B32:
            break
    un21 = un32 * B32 + un1 - q1 * v
    q0 = un21 // vn1
    rhat = un21 - q0 * vn1
    while q0 >= B32 or q0 * vn0 > B32 * rhat + un0:
        q0 -= ONE
        rhat += vn1
        if rhat >= B32:
            break
    r = (un21 * B32 + un0 - q0 * v) >> s
    return q1 * B32 + q0, r


# ---------------------------------------------------------------- exact capped rationals
# A value is (n, d): n / d >= 0, gcd(n, d) = 1, d >= 1, both below 2^64. Each op returns
# (ok, n, d); ok is False when the exact result doesn't fit (or is undefined).

@njit(inline="always")
def _mul(p, q, r, s):
    """p/q · r/s."""
    if p == ZERO or r == ZERO:
        return True, ZERO, ONE
    if s != ONE:
        g = _gcd(p, s)
        p //= g
        s //= g
    if q != ONE:
        g = _gcd(r, q)
        r //= g
        q //= g
    h, n = _mul64(p, r)
    if h != ZERO:
        return False, ZERO, ONE
    h, d = _mul64(q, s)
    if h != ZERO:
        return False, ZERO, ONE
    return True, n, d


@njit
def _addsub(p, q, r, s, sub):
    """p/q + r/s, or |p/q − r/s| when sub."""
    if q == s:
        if sub:
            n = p - r if p >= r else r - p
            if n == ZERO:
                return True, ZERO, ONE
            if q == ONE:
                return True, n, ONE
            g = _gcd(n, q)
            return True, n // g, q // g
        n = p + r
        if n >= p:  # no carry
            if q == ONE:
                return True, n, ONE
            g = _gcd(n, q)
            return True, n // g, q // g
        if q == ONE:
            return False, ZERO, ONE
        # p + r = 2^64 + n: reduce by gcd with q
        nh, nl, g, d0 = ONE, n, q, ONE
    else:
        g = _gcd(q, s)
        q1 = q // g
        s1 = s // g
        h, d0 = _mul64(q1, s1)
        if h != ZERO:
            return False, ZERO, ONE  # the reduced denominator is a multiple of q1·s1
        h1, l1 = _mul64(p, s1)
        h2, l2 = _mul64(r, q1)
        if sub:
            if h1 > h2 or (h1 == h2 and l1 >= l2):
                nh = h1 - h2 - (ONE if l1 < l2 else ZERO)
                nl = l1 - l2
            else:
                nh = h2 - h1 - (ONE if l2 < l1 else ZERO)
                nl = l2 - l1
        else:
            nl = l1 + l2
            nh = h1 + h2 + (ONE if nl < l1 else ZERO)
            if nh < h1:  # carry out of 128 bits: the numerator is >= 2^128
                return False, ZERO, ONE
        if g == ONE:  # then gcd(numerator, q·s) = 1
            if nh != ZERO:
                return False, ZERO, ONE
            return True, nl, d0
    # numerator nh·2^64 + nl over d0·g; the gcd divides g (Knuth 4.5.1)
    if nh >= g:  # numerator / g >= 2^64
        return False, ZERO, ONE
    _, rem = _divlu(nh, nl, g)
    g2 = _gcd(rem, g)
    if nh >= g2:
        return False, ZERO, ONE
    n, _ = _divlu(nh, nl, g2)
    h, d = _mul64(d0, g // g2)
    if h != ZERO:
        return False, ZERO, ONE
    return True, n, d


# ---------------------------------------------------------------- hash set of values

@njit(inline="always")
def _hash(n, d):
    h = n * U(0x9E3779B97F4A7C15) ^ (d * U(0xC2B2AE3D27D4EB4F) + U(0x632BE59BD9B4E019))
    h ^= h >> U(31)
    h *= U(0xBF58476D1CE4E5B9)
    h ^= h >> U(29)
    return h


@njit(inline="always")
def _insert(tn, td, n, d):
    """Add (n, d); 1 if new. td == 0 marks an empty slot."""
    mask = U(len(tn) - 1)
    i = _hash(n, d) & mask
    while True:
        k = td[i]
        if k == ZERO:
            tn[i] = n
            td[i] = d
            return 1
        if k == d and tn[i] == n:
            return 0
        i = (i + ONE) & mask


@njit
def _grow(tn, td):
    nn = np.zeros(2 * len(tn), np.uint64)
    nd = np.zeros(2 * len(tn), np.uint64)
    for i in range(len(tn)):
        if td[i] != ZERO:
            _insert(nn, nd, tn[i], td[i])
    return nn, nd


@njit
def _add_value(tn, td, count, n, d):
    count += _insert(tn, td, n, d)
    if 4 * count > 3 * len(tn):
        tn, td = _grow(tn, td)
    return tn, td, count


@njit
def _extract(tn, td, count):
    n = np.empty(count, np.uint64)
    d = np.empty(count, np.uint64)
    k = 0
    for i in range(len(tn)):
        if td[i] != ZERO:
            n[k] = tn[i]
            d[k] = td[i]
            k += 1
    return n, d


@njit(nogil=True)
def _combine(an, ad, bn, bd, tn, td, count, ints_only):
    """Insert a op b for a in A, b in B (both given by their nonnegative halves)."""
    has_e = np.zeros(65, np.bool_)
    has_int = False
    has_pos = False
    for j in range(len(bn)):
        if bd[j] == ONE:
            has_int = True
            if bn[j] != ZERO:
                has_pos = True
            if bn[j] <= U(64):
                has_e[np.int64(bn[j])] = True
    rn = np.zeros(4, np.uint64)
    rd = np.zeros(4, np.uint64)
    for i in range(len(an)):
        p = an[i]
        q = ad[i]
        for j in range(len(bn)):
            r = bn[j]
            s = bd[j]
            k = 0
            if not ints_only or q == s:
                ok, n, d = _addsub(p, q, r, s, False)
                if ok and (not ints_only or d == ONE):
                    rn[k] = n
                    rd[k] = d
                    k += 1
                ok, n, d = _addsub(p, q, r, s, True)
                if ok and (not ints_only or d == ONE):
                    rn[k] = n
                    rd[k] = d
                    k += 1
            # a·b is an integer only if q | r and s | p
            if not ints_only or ((q == ONE or r % q == ZERO) and (s == ONE or p % s == ZERO)):
                ok, n, d = _mul(p, q, r, s)
                if ok and (not ints_only or d == ONE):
                    rn[k] = n
                    rd[k] = d
                    k += 1
            # a/b = p·s / (q·r): an integer only if q | s and r | p
            if r != ZERO and (not ints_only or ((s == q or s % q == ZERO) and p % r == ZERO)):
                ok, n, d = _mul(p, q, s, r)
                if ok and (not ints_only or d == ONE):
                    rn[k] = n
                    rd[k] = d
                    k += 1
            for t in range(k):
                tn, td, count = _add_value(tn, td, count, rn[t], rd[t])
        # powers a^e, e an integer of B (|e| <= 64 unless a is 0 or 1)
        if p == ZERO:
            if has_pos:
                tn, td, count = _add_value(tn, td, count, ZERO, ONE)
            continue
        if p == ONE and q == ONE:
            if has_int:
                tn, td, count = _add_value(tn, td, count, ONE, ONE)
            continue
        if has_e[0]:
            tn, td, count = _add_value(tn, td, count, ONE, ONE)
        if ints_only and q != ONE and p != ONE:
            continue
        pk = ONE
        qk = ONE
        for e in range(1, 65):
            h1, pk = _mul64(pk, p)
            h2, qk = _mul64(qk, q)
            if h1 != ZERO or h2 != ZERO:
                break
            if has_e[e]:
                if not ints_only or qk == ONE:
                    tn, td, count = _add_value(tn, td, count, pk, qk)
                if not ints_only or pk == ONE:
                    tn, td, count = _add_value(tn, td, count, qk, pk)
    return tn, td, count


# ---------------------------------------------------------------- value sets

def chunk_value(dig: tuple, base: int):
    if len(dig) > 1 and dig[0] == 0:
        return None
    v = 0
    for d in dig:
        v = v * base + d
    return v


def _table_size(expect: int) -> int:
    size = 1 << 10
    while 3 * size < 4 * expect + 16:
        size <<= 1
    return size


def _build(dig: tuple, base: int, get, ints_only: bool, expect: int = 0):
    tn = np.zeros(_table_size(expect), np.uint64)
    td = np.zeros(len(tn), np.uint64)
    count = 0
    c = chunk_value(dig, base)
    if c is not None:
        if c >= 2**64:
            raise ValueError("chunk past the 64-bit cap")
        tn, td, count = _add_value(tn, td, count, U(c), ONE)
    for i in range(1, len(dig)):
        A = get(dig[:i])
        B = get(dig[i:])
        tn, td, count = _combine(A[0], A[1], B[0], B[1], tn, td, count, ints_only)
    return _extract(tn, td, count)


class ValueSets:
    """Value sets of digit strings in one base (nonnegative halves), memoized in memory and,
    for strings of at least `disk_len` digits, on disk (`cache_dir`)."""

    def __init__(self, base: int, cache_dir: Path | None = None, disk_len: int = 7):
        self.base = base
        self.memo: dict = {}
        self.cache_dir = cache_dir
        self.disk_len = disk_len

    def _path(self, dig, kind):
        return self.cache_dir / f"{kind}_{''.join(map(str, dig))}.npz"

    def get(self, dig: tuple):
        """(num, den): every nonnegative value the digits make (the set is that and its negatives)."""
        dig = tuple(dig)
        got = self.memo.get(dig)
        if got is not None:
            return got
        if self.cache_dir and len(dig) >= self.disk_len and self._path(dig, "full").exists():
            z = np.load(self._path(dig, "full"))
            got = (z["n"], z["d"])
        else:
            expect = 4 * max((len(self.get(dig[:i])[0]) * len(self.get(dig[i:])[0])
                              for i in range(1, len(dig))), default=1)
            got = _build(dig, self.base, self.get, False, min(expect, 1 << 26))
            if self.cache_dir and len(dig) >= self.disk_len:
                self.cache_dir.mkdir(parents=True, exist_ok=True)
                tmp = self._path(dig, "full").with_suffix(".tmp.npz")
                np.savez(tmp, n=got[0], d=got[1])
                os.replace(tmp, self._path(dig, "full"))
        self.memo[dig] = got
        return got

    def ints(self, dig: tuple) -> np.ndarray:
        """Sorted nonnegative integers the digits make (without building the full set)."""
        dig = tuple(dig)
        if dig in self.memo:
            n, d = self.memo[dig]
            return np.sort(n[d == ONE])
        if self.cache_dir and len(dig) >= self.disk_len and self._path(dig, "ints").exists():
            return np.load(self._path(dig, "ints"))["n"]
        n, _ = _build(dig, self.base, self.get, True, 1 << 20)
        n = np.sort(n)
        if self.cache_dir and len(dig) >= self.disk_len:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            tmp = self._path(dig, "ints").with_suffix(".tmp.npz")
            np.savez(tmp, n=n)
            os.replace(tmp, self._path(dig, "ints"))
        return n


def values(dig, base: int, sets: ValueSets | None = None) -> set:
    """The full value set as Python numbers (int or Fraction), as orderly_base.values gives it.
    For tests and small strings."""
    from fractions import Fraction
    sets = sets or ValueSets(base)
    n, d = sets.get(tuple(dig))
    out = set()
    for a, b in zip(n.tolist(), d.tolist()):
        v = a if b == 1 else Fraction(a, b)
        out.add(v)
        out.add(-v)
    return out


# ---------------------------------------------------------------- perfect powers, factoring

_SMALL_PRIMES = np.array([p for p in range(2, 1000) if all(p % q for q in range(2, int(p**0.5) + 1))],
                         np.uint64)
_ROOT_PRIMES = np.array([p for p in range(2, 64) if all(p % q for q in range(2, int(p**0.5) + 1))],
                        np.int64)


@njit(inline="always")
def _pow_is(c, k, v):
    """c^k == v (no overflow)."""
    x = ONE
    for _ in range(k):
        h, x = _mul64(x, c)
        if h != ZERO or x > v:
            return False
    return x == v


@njit
def _perfect_power(v, kprimes):
    """v = c^k for some c >= 2, k >= 2 (v >= 2)."""
    for k in kprimes:
        if k < 64 and (ONE << U(k)) > v:
            break
        r = np.float64(v) ** (1.0 / k)
        c0 = U(max(r - 1.0, 2.0)) if r > 3.0 else U(2)
        for t in range(4):
            c = c0 + U(t)
            if _pow_is(c, k, v):
                return True
    return False


@njit(parallel=True)
def radical_free_mask(vs):
    """For each v: v >= 2 and not a perfect power (OEIS A007916)."""
    out = np.zeros(len(vs), np.bool_)
    for i in prange(len(vs)):
        v = vs[i]
        out[i] = v >= U(2) and not _perfect_power(v, _ROOT_PRIMES)
    return out


@njit(inline="always")
def _mulmod(a, b, m):
    h, lo = _mul64(a, b)
    return _divlu(h, lo, m)[1]


@njit
def _powmod(a, e, m):
    r = ONE
    a = a % m
    while e != ZERO:
        if e & ONE:
            r = _mulmod(r, a, m)
        a = _mulmod(a, a, m)
        e >>= ONE
    return r


@njit
def _is_prime(n):
    if n < U(2):
        return False
    for p in _SMALL_PRIMES[:12]:
        if n % p == ZERO:
            return n == p
    d = n - ONE
    s = 0
    while d & ONE == ZERO:
        d >>= ONE
        s += 1
    # deterministic for n < 2^64 (Sinclair's bases)
    for a in (U(2), U(325), U(9375), U(28178), U(450775), U(9780504), U(1795265022)):
        a = a % n
        if a == ZERO:
            continue
        x = _powmod(a, d, n)
        if x == ONE or x == n - ONE:
            continue
        comp = True
        for _ in range(s - 1):
            x = _mulmod(x, x, n)
            if x == n - ONE:
                comp = False
                break
        if comp:
            return False
    return True


@njit(inline="always")
def _addmod(a, b, n):
    """(a + b) mod n for a, b < n (no wrap past 2^64)."""
    s = a + b
    if s < a or s >= n:
        s -= n
    return s


@njit
def _rho(n, seed):
    """A nontrivial factor of the odd composite n (Pollard–Brent)."""
    c = U(seed) % (n - ONE) + ONE
    while True:
        y = U(2)
        m = 64
        g = ONE
        r = 1
        q = ONE
        x = y
        ys = y
        while g == ONE:
            x = y
            for _ in range(r):
                y = _addmod(_mulmod(y, y, n), c, n)
            k = 0
            while k < r and g == ONE:
                ys = y
                for _ in range(min(m, r - k)):
                    y = _addmod(_mulmod(y, y, n), c, n)
                    q = _mulmod(q, x - y if x > y else y - x, n)
                g = _gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = ONE
            while g == ONE:
                ys = _addmod(_mulmod(ys, ys, n), c, n)
                g = _gcd(x - ys if x > ys else ys - x, n)
        if g != n:
            return g
        c += ONE


@njit
def _factor(n, ps, es):
    """Prime factorization of n >= 1 into ps[:k], es[:k]; returns k."""
    k = 0
    for p in _SMALL_PRIMES:
        if p * p > n:
            break
        if n % p == ZERO:
            e = 0
            while n % p == ZERO:
                n //= p
                e += 1
            ps[k] = p
            es[k] = e
            k += 1
    if n == ONE:
        return k
    stack = np.empty(64, np.uint64)
    top = 0
    stack[0] = n
    top = 1
    while top:
        top -= 1
        m = stack[top]
        if m < U(1000 * 1000) or _is_prime(m):  # no factor below 1000 left, so m < 10^6 is prime
            found = False
            for t in range(k):
                if ps[t] == m:
                    es[t] += 1
                    found = True
            if not found:
                ps[k] = m
                es[k] = 1
                k += 1
        else:
            f = _rho(m, 1)
            stack[top] = f
            stack[top + 1] = m // f
            top += 2
    return k


# ---------------------------------------------------------------- the x | u pairs

@njit
def _map_insert(keys, vals, x, bit):
    mask = U(len(keys) - 1)
    i = _hash(x, ONE) & mask
    while True:
        if keys[i] == ZERO:
            keys[i] = x
            vals[i] = bit
            return
        if keys[i] == x:
            vals[i] |= bit
            return
        i = (i + ONE) & mask


@njit(inline="always")
def _map_get(keys, vals, x):
    mask = U(len(keys) - 1)
    i = _hash(x, ONE) & mask
    while True:
        k = keys[i]
        if k == ZERO:
            return ZERO
        if k == x:
            return vals[i]
        i = (i + ONE) & mask


@njit
def _build_map(xs, bits):
    size = 1 << 4
    while 3 * size < 4 * len(xs) + 4:  # load at most 3/4
        size <<= 1
    keys = np.zeros(size, np.uint64)
    vals = np.zeros(size, np.uint64)
    for i in range(len(xs)):
        _map_insert(keys, vals, xs[i], bits[i])
    return keys, vals


@njit(parallel=True)
def _bad_counts(us, keys, vals, nkeys, maxx):
    """bad[k] = number of u in us with x | u for some x of X-key k (counted once per x)."""
    nch = 256
    bad = np.zeros((nch, nkeys), np.int64)
    for c in prange(nch):
        ps = np.empty(64, np.uint64)
        es = np.empty(64, np.int64)
        divs = np.empty(1 << 17, np.uint64)
        lo = len(us) * c // nch
        hi = len(us) * (c + 1) // nch
        for idx in range(lo, hi):
            u = us[idx]
            k = _factor(u, ps, es)
            nd = 1
            divs[0] = ONE
            for t in range(k):
                p = ps[t]
                cur = nd
                pk = ONE
                for _ in range(es[t]):
                    pk *= p
                    for j in range(cur):
                        divs[nd] = divs[j] * pk
                        nd += 1
            for j in range(1, nd):
                dv = divs[j]
                if dv <= maxx:
                    m = _map_get(keys, vals, dv)
                    while m != ZERO:
                        b = np.int64(trailing_zeros(m))
                        bad[c, b] += 1
                        m &= m - ONE
    return bad.sum(axis=0)


def xu_bad(S: dict, ukey, xkeys: list) -> dict:
    """{xkey: number of pairs (x, u) with x | u}, u from piece `ukey`, x from each of `xkeys`."""
    if len(xkeys) > 64:
        raise ValueError("at most 64 x pieces")
    xs = np.concatenate([np.asarray(S["x"][k], np.uint64) for k in xkeys] + [np.zeros(0, np.uint64)])
    bits = np.concatenate([np.full(len(S["x"][k]), U(1) << U(i), np.uint64) for i, k in enumerate(xkeys)]
                          + [np.zeros(0, np.uint64)])
    keys, vals = _build_map(xs, bits)
    us = np.asarray(S["u"][ukey], np.uint64)
    if not len(us) or not len(xs):
        return {k: 0 for k in xkeys}
    bad = _bad_counts(us, keys, vals, len(xkeys), U(xs.max()))
    return {k: int(bad[i]) for i, k in enumerate(xkeys)}


# ---------------------------------------------------------------- slot data and the certificate

def piece(pattern: tuple, h: int, L: int) -> tuple:
    return tuple(pattern[(h + i) % len(pattern)] for i in range(L))


def slot_data(ints_by_len: list, zmin: int = 73) -> list:
    """From the sorted nonnegative integers of the pieces of one start (lengths 1, 2, …), what
    orderly_base.slot_sets gives: per length, x (new radical-free), u (new >= 2), and the counts
    y (new nonzero, both signs), z (new positive) and zbig (new >= zmin)."""
    seen = np.zeros(0, np.uint64)
    out = []
    for ints in ints_by_len:
        pos = ints[ints >= ONE]
        new = np.setdiff1d(pos, seen, assume_unique=True)
        seen = np.union1d(seen, new)
        u = new[new >= U(2)]
        x = u[radical_free_mask(u)]
        out.append({"x": x, "u": u, "y": 2 * len(new), "z": len(new),
                    "zbig": int(np.count_nonzero(new >= U(zmin)))})
    return out


def peak_memory_mb() -> float:
    """Peak resident memory of this process, in MB (0 if unknown)."""
    try:
        if sys.platform == "win32":
            import ctypes
            from ctypes import wintypes

            class PMC(ctypes.Structure):
                _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
                    (k, ctypes.c_size_t) for k in ("PeakWorkingSetSize", "WorkingSetSize",
                                                   "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage",
                                                   "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage",
                                                   "PagefileUsage", "PeakPagefileUsage")]
            c = PMC()
            c.cb = ctypes.sizeof(PMC)
            k32 = ctypes.WinDLL("kernel32")
            k32.GetCurrentProcess.restype = wintypes.HANDLE
            f = k32.K32GetProcessMemoryInfo
            f.argtypes = [wintypes.HANDLE, ctypes.c_void_p, wintypes.DWORD]
            f(k32.GetCurrentProcess(), ctypes.byref(c), c.cb)
            return c.PeakWorkingSetSize / 2**20
        import resource
        return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
    except Exception:
        return 0.0


def _log(msg: str) -> None:
    print(msg, flush=True)


def slot_sets(base: int, pattern, max_len: int, cache: bool = True, verbose: bool = False,
              jobs: int = 1) -> dict:
    """orderly_base.slot_sets, compiled: S["x"], S["u"] as sorted uint64 arrays; S["y"], S["z"],
    S["zbig"] as counts. Value sets of pieces of 7+ digits are cached on disk (full sets of the
    shorter ones, integers only for max_len), so an interrupted run resumes per piece."""
    pattern = tuple(pattern)
    P = len(pattern)
    cdir = CHECKPOINTS / f"b{base}_c64" if cache else None
    sets = ValueSets(base, cdir)
    ints = {}
    for L in range(1, max_len + 1):
        t = time.perf_counter()
        sizes = []
        for h in range(P):
            dig = piece(pattern, h, L)
            if L < max_len:
                n, d = sets.get(dig)
                ints[h, L] = np.sort(n[d == ONE])
                sizes.append(len(n))
            else:
                ints[h, L] = sets.ints(dig)
                sizes.append(len(ints[h, L]))
        if verbose:
            what = "values" if L < max_len else "integers"
            _log(f"  {L} digits: {what} (nonnegative) {sizes}  [{time.perf_counter() - t:.0f}s]")
    S = {"x": {}, "u": {}, "y": {}, "z": {}, "zbig": {}}
    for h in range(P):
        rows = slot_data([ints[h, L] for L in range(1, max_len + 1)])
        for L, r in enumerate(rows, 1):
            for k in S:
                S[k][h, L] = r[k]
    return S


def xu_pairs(S: dict, verbose: bool = False, ckpt: Path | None = None) -> dict:
    """orderly_base.xu_pairs from compiled factoring: W[xkey, ukey] = |X|·|U| − #{x | u}.
    With `ckpt`, each u piece's counts are saved there and reused."""
    xkeys = sorted(S["x"])
    done = {}
    if ckpt and ckpt.exists():
        with open(ckpt, encoding="utf-8") as f:
            for line in f:
                r = json.loads(line)
                done[tuple(r["ukey"])] = {tuple(k): v for k, v in r["bad"]}
    W = {}
    for ukey in sorted(S["u"]):
        if ukey in done and set(done[ukey]) == set(xkeys):
            bad = done[ukey]
        else:
            t = time.perf_counter()
            bad = xu_bad(S, ukey, xkeys)
            if ckpt:
                ckpt.parent.mkdir(parents=True, exist_ok=True)
                with open(ckpt, "a", encoding="utf-8") as f:
                    f.write(json.dumps({"ukey": list(ukey), "bad": [[list(k), v] for k, v in bad.items()]}) + "\n")
            if verbose and len(S["u"][ukey]) > 100000:
                _log(f"  x | u pairs for u piece {ukey}: {sum(bad.values()):,} of "
                     f"{len(S['u'][ukey]):,} u  [{time.perf_counter() - t:.0f}s]")
        for xkey in xkeys:
            W[xkey, ukey] = len(S["x"][xkey]) * len(S["u"][ukey]) - bad[xkey]
    return W


def certificate(base: int, pattern, max_len: int, verbose: bool = True, max_height: int = 60) -> dict:
    """orderly_base.nested_certificate with the compiled sets; also the slot growth λ."""
    from . import orderly_base as ob
    pattern = tuple(pattern)
    t0 = time.perf_counter()
    S = slot_sets(base, pattern, max_len, verbose=verbose)
    t1 = time.perf_counter()
    name = f"xu_b{base}_p{''.join(map(str, pattern))}_L{max_len}.jsonl"
    W = xu_pairs(S, verbose=verbose, ckpt=CHECKPOINTS / name)
    t2 = time.perf_counter()
    r = ob.nested_certificate(base, pattern, max_len, max_height=max_height, S=S, W=W)
    r["growth"] = ob.slot_growth(base, len(pattern), S, W)
    r["times"] = (t1 - t0, t2 - t1, time.perf_counter() - t2)
    r["counts"] = {k: {key: (len(v) if hasattr(v, "__len__") else v) for key, v in S[k].items()} for k in S}
    return r


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cert", nargs=2, metavar=("BASE", "PATTERN"), help="nested certificate, compiled sets")
    ap.add_argument("--max-len", type=int, default=8)
    ap.add_argument("--max-height", type=int, default=60)
    args = ap.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    if args.cert:
        b, pat = int(args.cert[0]), [int(c) for c in args.cert[1]]
        t = time.perf_counter()
        r = certificate(b, pat, args.max_len, max_height=args.max_height)
        hist = ", ".join(f"{x:.3f}" for _, x in r["history"])
        _log(f"base {b}, pattern {args.cert[1]}, pieces up to {args.max_len} digits: lemma "
             f"{'PROVED at level ' + str(r['height']) if r['proved'] else 'not shown'}; slot growth "
             f"{r['growth']:.3f} per digit  [sets {r['times'][0]:.0f}s, x|u {r['times'][1]:.0f}s, "
             f"matrix {r['times'][2]:.0f}s; total {time.perf_counter() - t:.0f}s; peak memory "
             f"{peak_memory_mb():,.0f} MB]")
        _log(f"  spectral radius by level (from 2): {hist}")
        for k in ("x", "u", "z"):
            _log(f"  {k}: " + "; ".join(
                f"h{h} " + str([r['counts'][k][h, L] for L in range(1, args.max_len + 1)])
                for h in range(len(pat))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
