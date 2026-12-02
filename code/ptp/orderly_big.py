"""Value sets past the 64-bit cap, by fingerprints: a lower bound on what digit strings make.
Write-up: sequences/A080035/density.md ("Past the 64-bit cap").

`orderly_engine` keeps every value exactly, so it stops at numerators and denominators of 64
bits. Here a value of any size is kept by fingerprints instead:

- its residues mod two primes P1, P2 (~2^63) are its key: different keys are different values,
  so a set never counts one value twice (two different values with the same key are counted
  once: the counts can only come out low);
- its residues mod M (a product of small odd prime powers) and mod 2^64, for valuations and
  power-residue tests (each with a flag: unknown when a denominator wasn't invertible);
- exactly, as uint64 (num, den), when both fit (the exponents of a^e must be exact);
- upper bounds on log2 of its numerator and denominator (the cap is applied to those, so every
  kept value is a genuine value of the string with num, den < 2^CAP), and a lower bound on
  log2 |v| for integers;
- a flag "integer", set only when that is proved (an integer op on integers, or exact).

A set is closed under negation, so it stores one representative per pair {v, −v}: the one whose
residue mod P1 is at most P1/2 (all residues refer to that representative). With CAP = 64 every
value is exact and the sets are exactly orderly_engine's.

Residues are kept in Montgomery form (mod P1, P2, M); mod 2^64 plainly.
"""

from __future__ import annotations

import math
import os
import time
from pathlib import Path

import numpy as np
from numba import njit, prange
from numba.cpython.unsafe.numbers import trailing_zeros

from .orderly_engine import (ONE, S32, ZERO, U, _addsub, _gcd, _mul, _mul64, _perfect_power,
                             _ROOT_PRIMES, chunk_value)

# P − 1 is divisible by every prime up to 47 (P1) and up to 43, and 73 (P2); both are 1 mod 4.
P1 = 8608456956238879741
P2 = 3820166308847648761
SMALL = ((3, 5), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1),
         (37, 1), (41, 1))  # (p, e): M = Π p^e
M = math.prod(p**e for p, e in SMALL)
assert M < 2**63 and M % 2 == 1


def _mont_consts(n: int):
    inv = pow(n, -1, 2**64)
    return U(n), U((-inv) % 2**64), U(pow(2, 128, n)), U(pow(2, 64, n))


CHECKPOINTS = Path(__file__).resolve().parent.parent / "data" / "checkpoints" / "orderly_big"

N1, NI1, R21, ONE1 = _mont_consts(P1)
N2, NI2, R22, ONE2 = _mont_consts(P2)
NM, NIM, R2M, ONEM = _mont_consts(M)

# record layout: R[i] = (k1, k2, rM, r64, en, ed) uint64; F[i] = (hn, hd, lo) float32;
# FL[i] flags
K1, K2, RM, R64, EN, ED = range(6)
HN, HD, LO = range(3)
F_INT, F_VM, F_V64, F_EX, F_NEG = 1, 2, 4, 8, 16  # F_NEG: the representative is −(exact value)
EPS = np.float32(1e-3)  # rounding margin added to every bound (in bits)


# ---------------------------------------------------------------- Montgomery arithmetic

@njit(inline="always")
def _redc(hi, lo, n, ni):
    """(hi·2^64 + lo)·2^-64 mod n, for hi < n < 2^63."""
    m = lo * ni
    mh, ml = _mul64(m, n)
    t = hi + mh + (ONE if lo != ZERO else ZERO)
    if t >= n:
        t -= n
    return t


@njit(inline="always")
def _mm(a, b, n, ni):
    h, lo = _mul64(a, b)
    return _redc(h, lo, n, ni)


@njit(inline="always")
def _madd(a, b, n):
    s = a + b
    return s - n if s >= n else s


@njit(inline="always")
def _msub(a, b, n):
    return a - b if a >= b else a + n - b


@njit(inline="always")
def _mneg(a, n):
    return n - a if a != ZERO else ZERO


@njit(inline="always")
def _to_mont(x, n, ni, r2):
    return _mm(x % n, r2, n, ni)


@njit(inline="always")
def _from_mont(a, n, ni):
    return _redc(ZERO, a, n, ni)


@njit
def _mpow(a, e, n, ni, one):
    r = one
    while e != ZERO:
        if e & ONE:
            r = _mm(r, a, n, ni)
        a = _mm(a, a, n, ni)
        e >>= ONE
    return r


@njit(inline="always")
def _inv64(x):
    """x^-1 mod 2^64 for odd x."""
    inv = x
    for _ in range(6):
        inv *= U(2) - x * inv
    return inv


@njit
def _inv_mod(a, n):
    """a^-1 mod n (normal form), or 0 if gcd(a, n) > 1. n < 2^63."""
    t, newt = np.int64(0), np.int64(1)
    r, newr = np.int64(n), np.int64(a % n)
    while newr != 0:
        q = r // newr
        t, newt = newt, t - q * newt
        r, newr = newr, r - q * newr
    if r != 1:
        return ZERO
    if t < 0:
        t += np.int64(n)
    return U(t)


@njit(nogil=True)
def _batch_inv(R, j, nn, ni, one, I, ok, bit):
    """Montgomery's trick over the nonzero residues in column j (n prime)."""
    n = len(R)
    pref = np.empty(n, np.uint64)
    acc = one
    for i in range(n):
        pref[i] = acc
        if R[i, j] != ZERO:
            acc = _mm(acc, R[i, j], nn, ni)
    inv = _mpow(acc, nn - U(2), nn, ni, one)
    for i in range(n - 1, -1, -1):
        if R[i, j] != ZERO:
            I[i, j] = _mm(inv, pref[i], nn, ni)
            inv = _mm(inv, R[i, j], nn, ni)
            ok[i] |= np.uint8(bit)


@njit(nogil=True)
def inverses(R, FL):
    """Inverse residues of every record: (I, ok) with I[:, 0..3] = inverses mod P1, P2, M, 2^64
    (Montgomery form for the first three) and ok bits 1, 2, 4, 8 when each exists."""
    n = len(R)
    I = np.zeros((n, 4), np.uint64)
    ok = np.zeros(n, np.uint8)
    _batch_inv(R, 0, N1, NI1, ONE1, I, ok, 1)
    _batch_inv(R, 1, N2, NI2, ONE2, I, ok, 2)
    for i in range(n):
        if FL[i] & F_VM:
            a = _from_mont(R[i, RM], NM, NIM)
            v = _inv_mod(a, NM)
            if v != ZERO:
                I[i, 2] = _to_mont(v, NM, NIM, R2M)
                ok[i] |= np.uint8(4)
        if FL[i] & F_V64 and R[i, R64] & ONE:
            I[i, 3] = _inv64(R[i, R64])
            ok[i] |= np.uint8(8)
    return I, ok


# ---------------------------------------------------------------- the record store (hash set)

@njit(inline="always")
def _h2(a, b):
    h = a * U(0x9E3779B97F4A7C15) ^ (b * U(0xC2B2AE3D27D4EB4F) + U(0x632BE59BD9B4E019))
    h ^= h >> U(31)
    h *= U(0xBF58476D1CE4E5B9)
    h ^= h >> U(29)
    return h


@njit(nogil=True)
def _new_store(cap):
    size = 1 << 10
    while 3 * size < 4 * cap + 16:
        size <<= 1
    R = np.zeros((max(cap, 16), 6), np.uint64)
    F = np.zeros((max(cap, 16), 3), np.float32)
    FL = np.zeros(max(cap, 16), np.uint8)
    T = np.full(size, -1, np.int64)
    return R, F, FL, T


@njit(nogil=True)
def _rehash(R, T, count):
    size = 2 * len(T)
    T2 = np.full(size, -1, np.int64)
    mask = U(size - 1)
    for i in range(count):
        s = _h2(R[i, K1], R[i, K2]) & mask
        while T2[s] != -1:
            s = (s + ONE) & mask
        T2[s] = i
    return T2


@njit
def _score(fl, hn):
    return (np.int64(fl & F_EX) << 20) + (np.int64(fl & F_INT) << 19) + \
        (np.int64(fl & F_VM) << 17) + (np.int64(fl & F_V64) << 15) - np.int64(hn)


@njit(nogil=True)
def _put(R, F, FL, T, count, rec, f, fl):
    """Insert a record (canonical sign already applied); on a duplicate key keep the better
    derivation (exact, then integer, then valid residues, then smaller bounds), whole."""
    mask = U(len(T) - 1)
    s = _h2(rec[K1], rec[K2]) & mask
    while True:
        i = T[s]
        if i == -1:
            break
        if R[i, K1] == rec[K1] and R[i, K2] == rec[K2]:
            if _score(fl, f[HN] + f[HD]) > _score(FL[i], F[i, HN] + F[i, HD]):
                for t in range(6):
                    R[i, t] = rec[t]
                for t in range(3):
                    F[i, t] = f[t]
                FL[i] = fl
            return R, F, FL, T, count
        s = (s + ONE) & mask
    if count == len(R):
        R2 = np.zeros((2 * len(R), 6), np.uint64)
        F2 = np.zeros((2 * len(R), 3), np.float32)
        FL2 = np.zeros(2 * len(R), np.uint8)
        R2[:count] = R[:count]
        F2[:count] = F[:count]
        FL2[:count] = FL[:count]
        R, F, FL = R2, F2, FL2
    T[s] = count
    for t in range(6):
        R[count, t] = rec[t]
    for t in range(3):
        F[count, t] = f[t]
    FL[count] = fl
    count += 1
    if 4 * count > 3 * len(T):
        T = _rehash(R, T, count)
    return R, F, FL, T, count


@njit(inline="always")
def _canon(rec, fl):
    """Choose the representative of {v, −v}: residue mod P1 at most P1/2 (then mod P2, …)."""
    a = rec[K1]
    neg = False
    if a != ZERO:
        neg = a > N1 - a
    elif rec[K2] != ZERO:
        neg = rec[K2] > N2 - rec[K2]
    elif rec[RM] != ZERO:
        neg = rec[RM] > NM - rec[RM]
    else:
        neg = rec[R64] > ZERO - rec[R64]
    fl = np.int64(fl)
    if neg:
        rec[K1] = _mneg(rec[K1], N1)
        rec[K2] = _mneg(rec[K2], N2)
        rec[RM] = _mneg(rec[RM], NM)
        rec[R64] = ZERO - rec[R64]
        fl ^= F_NEG
    return fl


@njit(inline="always")
def _in_part(k1, k2, part, nparts):
    """Is the canonical key in this slice (canonical residue mod P2, mod nparts)? As _canon."""
    if nparts <= 1:
        return True
    if k1 != ZERO:
        if k1 > N1 - k1:
            k2 = _mneg(k2, N2)
    elif k2 > N2 - k2:
        k2 = N2 - k2
    return np.int64(k2 % U(nparts)) == part


@njit(inline="always")
def _lg(x):
    """log2 x rounded up (with a margin past float32 rounding); 0 for x <= 1."""
    return np.float32(np.log2(np.float64(x)) + 1e-4) if x > ONE else np.float32(0)


# ---------------------------------------------------------------- combining two sets

@njit(inline="always")
def _bits_lo_sum(loa, hna, lob, hnb):
    """Lower bound on log2|a ± b| for integers (both signs), when one clearly dominates."""
    if loa > hnb + np.float32(1):
        return np.float32(loa + np.log2(1.0 - 2.0 ** np.float64(hnb - loa))) - EPS
    if lob > hna + np.float32(1):
        return np.float32(lob + np.log2(1.0 - 2.0 ** np.float64(hna - lob))) - EPS
    return np.float32(0)


@njit
def _emit(R, F, FL, T, count, rec, f, fl, cap, ints_only, part, nparts):
    if not (fl & F_EX) and (f[HN] > cap or f[HD] > cap):  # exact values are below 2^64 <= 2^cap
        return R, F, FL, T, count
    if ints_only == 1 and not (fl & F_INT):
        return R, F, FL, T, count
    if ints_only == 2 and not (fl & (F_INT | F_EX)):
        return R, F, FL, T, count
    fl = _canon(rec, fl)
    if nparts > 1 and np.int64(rec[K2] % U(nparts)) != part:
        return R, F, FL, T, count  # another slice of the key space
    return _put(R, F, FL, T, count, rec, f, fl)


@njit
def _exact_signed(fa, fb, pa, qa, pb, qb, sub):
    """The representative of rep_a ± rep_b as an exact value, if it fits: (ok, n, d, neg)."""
    sa = (fa & F_NEG) != 0
    sb = (fb & F_NEG) != 0
    same = (sa == sb) != sub  # rep_a ± rep_b adds the magnitudes
    if same:
        ok, n, d = _addsub(pa, qa, pb, qb, False)
        return ok, n, d, sa
    ok, n, d = _addsub(pa, qa, pb, qb, True)
    # sign of |a| − |b|: compare pa·qb with pb·qa
    h1, l1 = _mul64(pa, qb)
    h2, l2 = _mul64(pb, qa)
    a_big = h1 > h2 or (h1 == h2 and l1 >= l2)
    return ok, n, d, sa if a_big else not sa


@njit(nogil=True)
def _combine(RA, FA, FLA, IA, OKA, RB, FB, FLB, IB, OKB, R, F, FL, T, count, cap, ints_only, part=0, nparts=1):
    """Insert every a op b (a from A, b from B, as classes {±a}, {±b}) into the store."""
    capf = np.float32(cap)
    rec = np.zeros(6, np.uint64)
    f = np.zeros(3, np.float32)
    nA = len(RA)
    nB = len(RB)
    # exact integer exponents of B, 1..cap
    has_e = np.zeros(cap + 1, np.bool_)
    has_int = False
    has_pos = False
    for j in range(nB):
        if FLB[j] & F_EX and RB[j, ED] == ONE:
            has_int = True
            if RB[j, EN] != ZERO:
                has_pos = True
            if RB[j, EN] <= U(cap):
                has_e[np.int64(RB[j, EN])] = True
    emax = 0
    for e in range(1, cap + 1):
        if has_e[e]:
            emax = e
    for i in range(nA):
        fa = FLA[i]
        exa = (fa & F_EX) != 0
        inta = (fa & F_INT) != 0
        for j in range(nB):
            fb = FLB[j]
            exb = (fb & F_EX) != 0
            intb = (fb & F_INT) != 0
            both_int = inta and intb
            vm = (fa & F_VM) != 0 and (fb & F_VM) != 0
            v64 = (fa & F_V64) != 0 and (fb & F_V64) != 0
            # ---- a + b and a − b
            if not ints_only or both_int or (exa and exb and (ints_only == 2 or RA[i, ED] == RB[j, ED])):
                for sub in (False, True):
                    if sub:
                        rec[K1] = _msub(RA[i, K1], RB[j, K1], N1)
                        rec[K2] = _msub(RA[i, K2], RB[j, K2], N2)
                        rec[RM] = _msub(RA[i, RM], RB[j, RM], NM)
                        rec[R64] = RA[i, R64] - RB[j, R64]
                    else:
                        rec[K1] = _madd(RA[i, K1], RB[j, K1], N1)
                        rec[K2] = _madd(RA[i, K2], RB[j, K2], N2)
                        rec[RM] = _madd(RA[i, RM], RB[j, RM], NM)
                        rec[R64] = RA[i, R64] + RB[j, R64]
                    if not _in_part(rec[K1], rec[K2], part, nparts):
                        continue
                    fl = 0
                    if vm:
                        fl |= F_VM
                    if v64:
                        fl |= F_V64
                    done = False
                    if exa and exb:
                        ok, n, d, neg = _exact_signed(fa, fb, RA[i, EN], RA[i, ED], RB[j, EN], RB[j, ED], sub)
                        if ok:
                            rec[EN] = n
                            rec[ED] = d
                            fl |= F_EX
                            if neg:
                                fl |= F_NEG
                            if d == ONE:
                                fl |= F_INT
                            f[HN] = _lg(n)
                            f[HD] = _lg(d)
                            f[LO] = _lg(n) - EPS - EPS if d == ONE else np.float32(0)
                            done = True
                    if not done:
                        rec[EN] = ZERO
                        rec[ED] = ZERO
                        if both_int:
                            fl |= F_INT
                            f[HN] = max(FA[i, HN], FB[j, HN]) + np.float32(1) + EPS
                            f[HD] = np.float32(0)
                            f[LO] = _bits_lo_sum(FA[i, LO], FA[i, HN], FB[j, LO], FB[j, HN])
                        else:
                            f[HN] = max(FA[i, HN] + FB[j, HD], FB[j, HN] + FA[i, HD]) + np.float32(1) + EPS
                            f[HD] = FA[i, HD] + FB[j, HD] + EPS
                            f[LO] = np.float32(0)
                    R, F, FL, T, count = _emit(R, F, FL, T, count, rec, f, fl, capf, ints_only, part, nparts)
            # ---- a · b and a / b
            for div in (False, True):
                if div and not (OKB[j] & 3) == 3:
                    continue  # b ≡ 0 mod P1 or P2 (b = 0, or a key we can't divide by)
                if ints_only and not div and not both_int and not (exa and exb):
                    continue
                if ints_only and div and not (exa and exb):
                    continue
                if div:
                    rec[K1] = _mm(RA[i, K1], IB[j, 0], N1, NI1)
                    rec[K2] = _mm(RA[i, K2], IB[j, 1], N2, NI2)
                else:
                    rec[K1] = _mm(RA[i, K1], RB[j, K1], N1, NI1)
                    rec[K2] = _mm(RA[i, K2], RB[j, K2], N2, NI2)
                if not _in_part(rec[K1], rec[K2], part, nparts):
                    continue
                fl = 0
                if div:
                    if (fa & F_VM) and (OKB[j] & 4):
                        rec[RM] = _mm(RA[i, RM], IB[j, 2], NM, NIM)
                        fl |= F_VM
                    else:
                        rec[RM] = ZERO
                    if (fa & F_V64) and (OKB[j] & 8):
                        rec[R64] = RA[i, R64] * IB[j, 3]
                        fl |= F_V64
                    else:
                        rec[R64] = ZERO
                else:
                    rec[RM] = _mm(RA[i, RM], RB[j, RM], NM, NIM)
                    rec[R64] = RA[i, R64] * RB[j, R64]
                    if vm:
                        fl |= F_VM
                    if v64:
                        fl |= F_V64
                neg = ((fa & F_NEG) != 0) != ((fb & F_NEG) != 0)
                done = False
                if exa and exb:
                    if div:
                        ok, n, d = _mul(RA[i, EN], RA[i, ED], RB[j, ED], RB[j, EN])
                    else:
                        ok, n, d = _mul(RA[i, EN], RA[i, ED], RB[j, EN], RB[j, ED])
                    if ok:
                        rec[EN] = n
                        rec[ED] = d
                        fl |= F_EX
                        if neg:
                            fl |= F_NEG
                        if d == ONE:
                            fl |= F_INT
                        f[HN] = _lg(n)
                        f[HD] = _lg(d)
                        f[LO] = _lg(n) - EPS - EPS if d == ONE else np.float32(0)
                        done = True
                if not done:
                    rec[EN] = ZERO
                    rec[ED] = ZERO
                    if div:
                        f[HN] = FA[i, HN] + FB[j, HD] + EPS
                        f[HD] = FA[i, HD] + FB[j, HN] + EPS
                        f[LO] = np.float32(0)
                    else:
                        f[HN] = FA[i, HN] + FB[j, HN] + EPS
                        f[HD] = FA[i, HD] + FB[j, HD] + EPS
                        if both_int:
                            fl |= F_INT
                            f[LO] = FA[i, LO] + FB[j, LO] - EPS
                        else:
                            f[LO] = np.float32(0)
                R, F, FL, T, count = _emit(R, F, FL, T, count, rec, f, fl, capf, ints_only, part, nparts)
        # ---- powers a^e, e an exact integer of B
        if exa and RA[i, EN] == ZERO:
            if has_pos:
                rec[K1] = ZERO
                rec[K2] = ZERO
                rec[RM] = ZERO
                rec[R64] = ZERO
                rec[EN] = ZERO
                rec[ED] = ONE
                f[HN] = np.float32(0)
                f[HD] = np.float32(0)
                f[LO] = np.float32(0)
                R, F, FL, T, count = _emit(R, F, FL, T, count, rec, f,
                                           F_EX | F_INT | F_VM | F_V64, capf, ints_only, part, nparts)
            continue
        if (OKA[i] & 3) != 3:
            continue  # a ≡ 0 mod P1 or P2 but a ≠ 0: skip its powers
        one_like = exa and RA[i, EN] == ONE and RA[i, ED] == ONE
        if has_e[0] or (one_like and has_int):
            rec[K1] = ONE1
            rec[K2] = ONE2
            rec[RM] = ONEM
            rec[R64] = ONE
            rec[EN] = ONE
            rec[ED] = ONE
            f[HN] = np.float32(0)
            f[HD] = np.float32(0)
            f[LO] = np.float32(0)
            R, F, FL, T, count = _emit(R, F, FL, T, count, rec, f,
                                       F_EX | F_INT | F_VM | F_V64, capf, ints_only, part, nparts)
        if one_like:
            continue
        hn = FA[i, HN]
        hd = FA[i, HD]
        if max(hn, hd) <= np.float32(0.5):
            continue  # |a| = 1 (inexactly): its powers are ±1, already there
        if ints_only == 1 and not inta and not (exa and RA[i, EN] == ONE):
            continue
        if ints_only == 2 and not inta and not exa:
            continue
        # running powers of the representative and of its inverse
        p1 = ONE1
        p2 = ONE2
        pm = ONEM
        p64 = ONE
        q1 = ONE1
        q2 = ONE2
        qm = ONEM
        q64 = ONE
        pk = ONE
        qk = ONE
        exact_ok = exa
        negs = (fa & F_NEG) != 0
        for e in range(1, emax + 1):
            if np.float32(e) * hn > capf + np.float32(1) and np.float32(e) * hd > capf + np.float32(1):
                break
            if max(np.float32(e) * hn, np.float32(e) * hd) > capf + np.float32(1):
                break
            p1 = _mm(p1, RA[i, K1], N1, NI1)
            p2 = _mm(p2, RA[i, K2], N2, NI2)
            pm = _mm(pm, RA[i, RM], NM, NIM)
            p64 = p64 * RA[i, R64]
            q1 = _mm(q1, IA[i, 0], N1, NI1)
            q2 = _mm(q2, IA[i, 1], N2, NI2)
            qm = _mm(qm, IA[i, 2], NM, NIM)
            q64 = q64 * IA[i, 3]
            if exact_ok:
                h1, pk2 = _mul64(pk, RA[i, EN])
                h2, qk2 = _mul64(qk, RA[i, ED])
                if h1 != ZERO or h2 != ZERO:
                    exact_ok = False
                else:
                    pk = pk2
                    qk = qk2
            if not has_e[e]:
                continue
            sgn = negs and (e % 2 == 1)
            for inv in (False, True):
                if not _in_part(q1 if inv else p1, q2 if inv else p2, part, nparts):
                    continue
                fl = 0
                if inv:
                    rec[K1] = q1
                    rec[K2] = q2
                    if (fa & F_VM) and (OKA[i] & 4):
                        rec[RM] = qm
                        fl |= F_VM
                    else:
                        rec[RM] = ZERO
                    if (fa & F_V64) and (OKA[i] & 8):
                        rec[R64] = q64
                        fl |= F_V64
                    else:
                        rec[R64] = ZERO
                else:
                    rec[K1] = p1
                    rec[K2] = p2
                    rec[RM] = pm
                    rec[R64] = p64
                    if fa & F_VM:
                        fl |= F_VM
                    if fa & F_V64:
                        fl |= F_V64
                if exact_ok:
                    n = qk if inv else pk
                    d = pk if inv else qk
                    rec[EN] = n
                    rec[ED] = d
                    fl |= F_EX
                    if sgn:
                        fl |= F_NEG
                    if d == ONE:
                        fl |= F_INT
                    f[HN] = _lg(n)
                    f[HD] = _lg(d)
                    f[LO] = _lg(n) - EPS - EPS if d == ONE else np.float32(0)
                else:
                    rec[EN] = ZERO
                    rec[ED] = ZERO
                    ef = np.float32(e)
                    f[HN] = ef * (hd if inv else hn) + EPS
                    f[HD] = ef * (hn if inv else hd) + EPS
                    if not inv and inta:
                        fl |= F_INT
                        f[LO] = ef * FA[i, LO] - EPS
                    elif inv and exa and RA[i, EN] == ONE:  # (1/n)^-e = n^e
                        fl |= F_INT
                        f[LO] = ef * (_lg(RA[i, ED]) - EPS) - EPS
                    else:
                        f[LO] = np.float32(0)
                R, F, FL, T, count = _emit(R, F, FL, T, count, rec, f, fl, capf, ints_only, part, nparts)
    return R, F, FL, T, count


# ---------------------------------------------------------------- sets of digit strings

class BigSet:
    """One value set: records R (n, 6), F (n, 3), FL (n,), and their inverses on demand."""

    def __init__(self, R, F, FL):
        self.R, self.F, self.FL = R, F, FL
        self._inv = None

    def __len__(self):
        return len(self.R)

    def inv(self):
        if self._inv is None:
            self._inv = inverses(self.R, self.FL)
        return self._inv

    def drop_inv(self):
        self._inv = None


@njit(nogil=True)
def _leaf(c):
    R, F, FL, T = _new_store(16)
    rec = np.zeros(6, np.uint64)
    f = np.zeros(3, np.float32)
    rec[K1] = _to_mont(c, N1, NI1, R21)
    rec[K2] = _to_mont(c, N2, NI2, R22)
    rec[RM] = _to_mont(c, NM, NIM, R2M)
    rec[R64] = c
    rec[EN] = c
    rec[ED] = ONE
    f[HN] = _lg(c)
    f[LO] = _lg(c) - EPS - EPS
    fl = _canon(rec, F_EX | F_INT | F_VM | F_V64)
    R, F, FL, T, count = _put(R, F, FL, T, 0, rec, f, fl)
    return R[:count].copy(), F[:count].copy(), FL[:count].copy()


def build(dig: tuple, base: int, get, cap: int, ints_only: bool = False, expect: int = 1 << 12) -> BigSet:
    """The set of a digit string from the sets of its splits (`get(sub) -> BigSet`)."""
    R, F, FL, T = _new_store(expect)
    count = 0
    c = chunk_value(dig, base)
    if c is not None:
        if c >= 2**64:
            raise ValueError("chunk past 64 bits")
        lr, lf, lfl = _leaf(U(c))
        R, F, FL, T, count = _put(R, F, FL, T, 0, lr[0], lf[0], lfl[0])
    for i in range(1, len(dig)):
        A, B = get(dig[:i]), get(dig[i:])
        IA, OKA = A.inv()
        IB, OKB = B.inv()
        R, F, FL, T, count = _combine(A.R, A.F, A.FL, IA, OKA, B.R, B.F, B.FL, IB, OKB,
                                      R, F, FL, T, count, cap, 1 if ints_only else 0)
    return BigSet(R[:count].copy(), F[:count].copy(), FL[:count].copy())


def _slice(s: BigSet, a: int, b: int) -> BigSet:
    out = BigSet(s.R[a:b], s.F[a:b], s.FL[a:b])
    I, ok = s.inv()
    out._inv = (I[a:b], ok[a:b])
    return out


def _blocks(A: BigSet, B: BigSet, chunk: int):
    """Pairs of row blocks of A and B with about `chunk` results each (6 per pair at most)."""
    nb = min(len(B), max(1, chunk // 6))
    na = max(1, chunk // (6 * nb))
    for b0 in range(0, len(B), nb):
        Bb = _slice(B, b0, b0 + nb) if nb < len(B) else B
        for a0 in range(0, len(A), na):
            yield (_slice(A, a0, a0 + na) if na < len(A) else A), Bb


def stream(sets: "BigSets", dig, full_len: int, chunk: int):
    """The values of a digit string that are proved integers or exact (below 2^64), as BigSet
    chunks (with repeats across chunks): the full set when the string is at most `full_len` long,
    else built split by split without storing it. Only these can lead to a proved integer: an
    integer result needs integer operands (+ − ×, a^e) or exact ones (the exact paths)."""
    dig = tuple(dig)
    if len(dig) <= full_len:
        yield sets.get(dig)
        return
    c = chunk_value(dig, sets.base)
    if c is not None:
        lr, lf, lfl = _leaf(U(c))
        yield BigSet(lr, lf, lfl)
    for i in range(1, len(dig)):
        for Lc in stream(sets, dig[:i], full_len, chunk):
            for Rc in stream(sets, dig[i:], full_len, chunk):
                for Ab, Bb in _blocks(Lc, Rc, chunk):
                    R, F, FL, T = _new_store(min(6 * len(Ab) * len(Bb), chunk) + 16)
                    IA, OKA = Ab.inv()
                    IB, OKB = Bb.inv()
                    R, F, FL, T, count = _combine(Ab.R, Ab.F, Ab.FL, IA, OKA, Bb.R, Bb.F, Bb.FL, IB, OKB,
                                                  R, F, FL, T, 0, sets.cap, 2)
                    yield BigSet(R[:count], F[:count], FL[:count])


def ints_streamed(sets: "BigSets", dig, full_len: int, chunk: int = 1 << 23, part: int = 0, nparts: int = 1,
                  expect: int = 1 << 20) -> BigSet:
    """The integers of a digit string (any length), from streamed sides; with nparts > 1 only
    those whose key is `part` mod nparts (the residue mod P2), to bound the memory."""
    dig = tuple(dig)
    R, F, FL, T = _new_store(expect)
    count = 0
    c = chunk_value(dig, sets.base)
    if c is not None and (nparts == 1 or _leaf(U(c))[0][0, K2] % nparts == part):
        lr, lf, lfl = _leaf(U(c))
        R, F, FL, T, count = _put(R, F, FL, T, 0, lr[0], lf[0], lfl[0])
    for i in range(1, len(dig)):
        for Lc in stream(sets, dig[:i], full_len, chunk):
            for Rc in stream(sets, dig[i:], full_len, chunk):
                IA, OKA = Lc.inv()
                IB, OKB = Rc.inv()
                R, F, FL, T, count = _combine(Lc.R, Lc.F, Lc.FL, IA, OKA, Rc.R, Rc.F, Rc.FL, IB, OKB,
                                              R, F, FL, T, count, sets.cap, True, part, nparts)
    return BigSet(R[:count].copy(), F[:count].copy(), FL[:count].copy())


class BigSets:
    """Value sets of digit strings in one base at one cap (memoized)."""

    def __init__(self, base: int, cap: int):
        self.base, self.cap = base, cap
        self.memo: dict = {}

    def get(self, dig) -> BigSet:
        dig = tuple(dig)
        s = self.memo.get(dig)
        if s is None:
            expect = max([4 * len(self.get(dig[:i])) * len(self.get(dig[i:])) for i in range(1, len(dig))]
                         + [16])
            s = build(dig, self.base, self.get, self.cap, False, min(expect, 1 << 24))
            self.memo[dig] = s
        return s

    def ints(self, dig) -> BigSet:
        """Only the integers of a string (built without its full set)."""
        dig = tuple(dig)
        if dig in self.memo:
            s = self.memo[dig]
            k = (s.FL & F_INT) != 0
            return BigSet(s.R[k], s.F[k], s.FL[k])
        return build(dig, self.base, self.get, self.cap, True, 1 << 16)


# ---------------------------------------------------------------- helpers for tests

def key_of(v, sign_free: bool = True) -> tuple:
    """The key (Montgomery residues mod P1, P2, canonical sign) of a rational v."""
    from fractions import Fraction
    v = Fraction(v)
    out = []
    for p in (P1, P2):
        r = v.numerator % p * pow(v.denominator, -1, p) % p
        out.append(r * 2**64 % p)
    k1, k2 = out
    if k1 > P1 - k1 or (k1 == 0 and k2 > P2 - k2):
        k1, k2 = (P1 - k1) % P1, (P2 - k2) % P2
    return k1, k2


# ---------------------------------------------------------------- certifying the slot values
#
# x must be an integer that is not a perfect power, with |x| < 2^Bx; u an integer with
# 2 <= |u| < 2^Bu; y a nonzero integer with |y| < 2^By. For an exact value these are checked
# directly. Otherwise x = c^k (k prime, c >= 2) is excluded for each k <= log2|x|:
# - by a valuation: if v_p(x) = j is known for some p in {2, 3, 5, 7} and 1 <= j, k ∤ j;
# - for k <= 47, by a k-th power residue test: x is not a k-th power mod some prime q with
#   k | q − 1 (P1, P2, or a small prime of M; for k = 2 only q = 1 mod 4, as the sign of the
#   stored representative is unknown);
# - for k >= 53, by a valuation v_p(x) in 1..52 (then k ∤ v_p(x)), or, for |x| < 2^BLIST, by its
#   key: every c^k < 2^BLIST with k >= 53 has c < 2^(BLIST/53), and their keys are listed
#   (`power_keys`); a key not in the list is not such a power.

KPRIMES = np.array([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], np.int64)
SMALLP = np.array([p for p, _ in SMALL], np.int64)
KLIST_MIN = 53
BLIST = 1024  # powers c^k (k >= 53) are listed below 2^BLIST
Z1A = 63  # slot-free level-1 exponents z < 2^Z1A when level 1 also has slots (x^z·u + y, z >= 2^80)
BZ = 4000  # level-1 exponents z (of x^z) are below 2^BZ (or less, see z_height)


def matveev_bits(Bx: int, Bu: int, By: int) -> int:
    """The least t such that every E >= 2^t decodes x^E·u + y (density.md): Matveev's bound for
    x', x, u'/u (heights at most Bx·ln 2, Bx·ln 2, Bu·ln 2) beats |Λ| <= 2^(By+1−E), with
    max(E, E') <= Bx·E + Bu + 2, and E >= 2·Bx·Bu for the product case."""
    C = 1.4 * 30**6 * 3**4.5 * (Bx * math.log(2)) ** 2 * (Bu * math.log(2))
    t = max(1, math.ceil(math.log2(2 * Bx * Bu)))
    while True:
        E = 2.0**t  # the gap grows with E, so checking E = 2^t suffices
        if (E - By - 1) * math.log(2) > C * (1 + math.log(Bx * E + Bu + 2)) * 1.001:
            return t
        t += 1


def z1a_bits(Bx: int, Bu: int, By: int) -> int:
    """With slots at level 1, the slot-free x^z keep z < 2^z1a_bits, so that they stay below
    2^(Bx·2^z1a_bits) < 2^(2^matveev_bits), the least slotted level-1 value."""
    return min(Z1A, matveev_bits(Bx, Bu, By) - math.ceil(math.log2(Bx)) - 1)


def z_min(By: int) -> int:
    """Level 1 is x^z with z >= z_min: above every single piece value used as y (|y| < 2^By), and
    E >= 2^80 above it for Matveev's bound."""
    return max(80, By + 1)  # >= matveev_bits for the heights used here (checked in certificate)


def z_height(Bx: int, By: int) -> int:
    """z < 2^z_height keeps level 1 (x^z < 2^(Bx·2^z_height)) below level 2 (>= 2^(2^z_min))."""
    return min(BZ, z_min(By) - math.ceil(math.log2(Bx)) - 2)


def power_keys(Bx: int) -> np.ndarray:
    """Keys (k1, k2) of every c^k < 2^Bx with c >= 2 and k a prime >= 53, sorted."""
    ks = [k for k in range(KLIST_MIN, Bx + 1) if all(k % q for q in range(2, int(k**0.5) + 1))]
    out = set()
    R1, R2 = 2**64 % P1, 2**64 % P2
    for k in ks:
        c = 2
        while c.bit_length() * k <= Bx + k:  # c^k < 2^Bx needs c < 2^(Bx/k)
            if (c**k).bit_length() > Bx:
                break
            a, b = pow(c, k, P1) * R1 % P1, pow(c, k, P2) * R2 % P2
            if a > P1 - a or (a == 0 and b > P2 - b):
                a, b = (P1 - a) % P1, (P2 - b) % P2
            out.add((a, b))
            c += 1
    arr = np.array(sorted(out), np.uint64).reshape(-1, 2)
    return arr


@njit
def _key_table(keys):
    size = 16
    while size < 2 * len(keys) + 2:
        size <<= 1
    T = np.full(size, -1, np.int64)
    mask = U(size - 1)
    for i in range(len(keys)):
        s = _h2(keys[i, 0], keys[i, 1]) & mask
        while T[s] != -1:
            s = (s + ONE) & mask
        T[s] = i
    return T


@njit
def _key_in(keys, T, a, b):
    mask = U(len(T) - 1)
    s = _h2(a, b) & mask
    while True:
        i = T[s]
        if i == -1:
            return False
        if keys[i, 0] == a and keys[i, 1] == b:
            return True
        s = (s + ONE) & mask


@njit(inline="always")
def _powmod_small(a, e, p):
    r = np.int64(1)
    a = a % p
    while e:
        if e & 1:
            r = r * a % p
        a = a * a % p
        e >>= 1
    return r


@njit
def _valuations(r, fl, x_exact):
    """(v2, v3, v5, v7) of an integer record: exact if 0 <= v < 99, 99 if unknown or past what
    the residues show; and the lower bounds (unknown -> 0, past -> the residue's power)."""
    vex = np.full(4, 99, np.int64)
    vlo = np.zeros(4, np.int64)
    if fl & F_EX:
        n = r[EN]
        if n == ZERO:
            return vex, vlo
        for t, p in enumerate((2, 3, 5, 7)):
            v = 0
            while n % U(p) == ZERO:
                n //= U(p)
                v += 1
            vex[t] = v
            vlo[t] = v
        return vex, vlo
    if fl & F_V64:
        x = r[R64]
        if x != ZERO:
            v = np.int64(trailing_zeros(x))
            vex[0] = v
            vlo[0] = v
        else:
            vlo[0] = 64
    if fl & F_VM:
        xm = np.int64(_from_mont(r[RM], NM, NIM))
        for t, (p, e) in enumerate(((3, 5), (5, 3), (7, 2))):
            v = 0
            y = xm
            while v < e and y % p == 0:
                y //= p
                v += 1
            if v < e:
                vex[t + 1] = v
            vlo[t + 1] = v
    return vex, vlo


@njit
def _not_power(r, f, fl, pk_keys, pk_T, blist):
    """Certified: the integer record is not ±c^k for any c >= 2, k >= 2 (and not 0, ±1)."""
    if fl & F_EX:
        n = r[EN]
        return n >= U(2) and not _perfect_power(n, _ROOT_PRIMES)
    x1 = _from_mont(r[K1], N1, NI1)
    if x1 == ZERO or x1 == ONE or x1 == N1 - ONE:
        return False
    vex, vlo = _valuations(r, fl, False)
    kmax = np.int64(f[HN]) + 1
    xm = np.int64(_from_mont(r[RM], NM, NIM)) if fl & F_VM else np.int64(0)
    for k in KPRIMES:
        if k > kmax:
            return True
        done = False
        for t in range(4):
            if 1 <= vex[t] < 99 and vex[t] % k != 0:
                done = True
        if not done and _mpow(r[K1], (N1 - ONE) // U(k), N1, NI1, ONE1) != ONE1:
            done = True
        if not done and (np.int64(P2 - 1) % k == 0) and r[K2] != ZERO and \
                _mpow(r[K2], (N2 - ONE) // U(k), N2, NI2, ONE2) != ONE2:
            done = True
        if not done and fl & F_VM:
            for p in SMALLP:
                if (p - 1) % k == 0 and (k != 2 or p % 4 == 1) and xm % p != 0 and \
                        _powmod_small(xm % p, (p - 1) // k, p) != 1:
                    done = True
                    break
        if not done:
            return False
    if kmax < KLIST_MIN:
        return True
    for t in range(4):
        if 1 <= vex[t] < KLIST_MIN:
            return True  # k ∤ v for every prime k >= 53
    if f[HN] > blist:
        return False  # past the listed powers
    return not _key_in(pk_keys, pk_T, r[K1], r[K2])


@njit(parallel=True)
def classify(R, F, FL, Bx, Bu, By, pk_keys, pk_T, blist, zmin, Bz):
    """Per integer record: is it an x, a u, a y; can it be a level-1 exponent z (z >= zmin,
    z < 2^Bz); its valuations (exact, and lower bounds)."""
    n = len(R)
    isx = np.zeros(n, np.bool_)
    isu = np.zeros(n, np.bool_)
    isy = np.zeros(n, np.bool_)
    zok = np.zeros(n, np.bool_)
    vex = np.zeros((n, 4), np.int8)
    vlo = np.zeros((n, 4), np.int8)
    lzmin = np.float32(np.log2(np.float64(zmin)))
    for i in prange(n):
        if not (FL[i] & F_INT):
            continue
        ex = (FL[i] & F_EX) != 0
        hn = F[i, HN]
        nonzero = (ex and R[i, EN] != ZERO) or (not ex and (R[i, K1] != ZERO or R[i, K2] != ZERO))
        x1 = _from_mont(R[i, K1], N1, NI1)
        big2 = (ex and R[i, EN] >= U(2)) or (not ex and x1 != ZERO and x1 != ONE and x1 != N1 - ONE)
        isy[i] = nonzero and hn <= By
        isu[i] = big2 and hn <= Bu
        if ex:
            zok[i] = R[i, EN] >= U(zmin)
        else:
            zok[i] = nonzero and F[i, LO] >= lzmin and hn <= np.float32(Bz)
        if hn <= Bx and big2:
            isx[i] = _not_power(R[i], F[i], FL[i], pk_keys, pk_T, blist)
        a, b = _valuations(R[i], FL[i], False)
        for t in range(4):
            vex[i, t] = min(a[t], 99)
            vlo[i, t] = min(b[t], 99)
    return isx, isu, isy, zok, vex, vlo


# ---------------------------------------------------------------- the certificate

@njit(nogil=True)
def _new_mask(R, FL, seen_keys, seen_T):
    out = np.zeros(len(R), np.bool_)
    for i in range(len(R)):
        if FL[i] & F_INT and not _key_in(seen_keys, seen_T, R[i, K1], R[i, K2]):
            out[i] = True
    return out


VCAP = np.array([8, 5, 3, 2], np.int64)  # valuations of 2, 3, 5, 7 kept up to these
GRID = (9, 6, 4, 3)
NCLS = 9 * 6 * 4 * 3


def _code(v):
    a = np.minimum(v.astype(np.int64), VCAP)
    return ((a[:, 0] * 6 + a[:, 1]) * 4 + a[:, 2]) * 3 + a[:, 3]


def _compact(R, F, FL, isx, isu, isy, zok, vex, vlo, Bz=BZ, T1b=80, Z1a=Z1A) -> dict:
    """What the certificate needs from a piece's new integers. x: classes of its valuation lower
    bounds (capped at VCAP), and the sizes of those with no known factor 2, 3, 5, 7; u: classes of
    its exact valuations (VCAP = "that many or more, or unknown") and its sizes; the exact x and u
    (for exact x ∤ u counts); the counts of y and of level-1 exponents."""
    ex = (FL & F_EX) != 0
    xc = _code(vlo[isx])
    uc = _code(vex[isu])
    exx, exu = ex[isx], ex[isu]
    xlo = F[isx, LO]
    zero = xc == 0
    hn, lo = F[:, HN], F[:, LO]
    return {"nx": int(isx.sum()), "nu": int(isu.sum()), "y": 2 * int(isy.sum()), "z": int(isy.sum()),
            "zbig": int(zok.sum()),
            # level 1 split: x^z with z < 2^Z1A (no slots), x^z·u + y with z >= 2^80 (slots)
            "z1a": int((zok & ((ex & (R[:, EN] < U(1) << U(Z1a))) | (~ex & (hn < np.float32(Z1a))))).sum()),
            "z1b": int((isy & (lo >= np.float32(T1b)) & (hn <= np.float32(Bz))).sum()),
            "hx": np.bincount(xc, minlength=NCLS), "hx_ex": np.bincount(xc[exx], minlength=NCLS),
            "xlo0": np.sort(xlo[zero]), "xlo0_ex": np.sort(xlo[zero & exx]),
            "hu": np.bincount(uc, minlength=NCLS), "hu_ex": np.bincount(uc[exu], minlength=NCLS),
            "uhi": np.sort(F[isu, HN]), "uhi_ex": np.sort(F[isu & ex, HN]),
            "x_exact": np.sort(R[isx & ex, EN]), "u_exact": np.sort(R[isu & ex, EN])}


def _merge(a: dict, b: dict) -> dict:
    out = {}
    for k, v in a.items():
        if isinstance(v, np.ndarray) and k.startswith("h"):
            out[k] = v + b[k]
        elif isinstance(v, np.ndarray):
            out[k] = np.sort(np.concatenate([v, b[k]]))
        else:
            out[k] = v + b[k]
    return out


def _suffix(h):
    g = h.reshape(GRID)[::-1, ::-1, ::-1, ::-1]
    g = g.cumsum(0).cumsum(1).cumsum(2).cumsum(3)
    return g[::-1, ::-1, ::-1, ::-1].reshape(-1)


def _agg_bad(hx, xlo0, Su, uhi):
    """Upper bound on #{(x, u): x | u}. An x of class a ≠ 0 (some valuation lower bound a_p > 0)
    is certified against every u with a known v_p(u) < a_p, so the rest is Su[a] (suffix sums
    over u's classes); an x of class 0 is certified against the u with |u| < |x| (uhi < xlo)."""
    bad = int((hx[1:].astype(np.int64) * Su[1:].astype(np.int64)).sum())
    if len(xlo0) and len(uhi):
        bad += len(uhi) * len(xlo0) - int(np.searchsorted(uhi, xlo0, side="left").sum())
    return bad


def _parallel_slices(sets, dig, full_len, nparts, expect, jobs):
    """Yield the key-space slices of a long piece's integers, `jobs` slices built at a time in
    threads (the numba kernels release the GIL; the full sets are shared, their inverses
    computed first)."""
    from concurrent.futures import ThreadPoolExecutor
    for k in list(sets.memo):
        sets.memo[k].inv()
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(ints_streamed, sets, dig, full_len, 1 << 22, q, nparts, expect)
                for q in range(min(jobs, nparts))]
        nxt = len(futs)
        while futs:
            s = futs.pop(0).result()
            if nxt < nparts:
                futs.append(ex.submit(ints_streamed, sets, dig, full_len, 1 << 22, nxt, nparts, expect))
                nxt += 1
            yield s
            del s


def piece_data(sets: BigSets, pattern, max_len: int, Bx: int, Bu: int, By: int, verbose=False,
               ckpt: bool = True, full_len: int = 8, part_size: int = 24_000_000, jobs: int = 2) -> dict:
    """For each start h and length L: the new integers of the piece, certified as x, u, y (as
    `_compact` summaries). Pieces longer than full_len + 1 are built by streaming, in slices of
    the key space of about part_size integers each."""
    from .orderly_engine import piece
    pk = power_keys(min(Bx, BLIST))
    pT = _key_table(pk)
    zmin, Bz = z_min(By), z_height(Bx, By)
    P = len(pattern)
    D = {}
    tag = f"v6_b{sets.base}_c{sets.cap}_x{Bx}_u{Bu}_y{By}"
    cdir = CHECKPOINTS / tag if ckpt else None
    for h in range(P):
        seen = np.zeros((0, 2), np.uint64)
        nint_prev = 1
        for L in range(1, max_len + 1):
            t = time.perf_counter()
            dig = piece(pattern, h, L)
            name = "".join(map(str, dig))
            if cdir and (cdir / f"{name}.npz").exists():
                z = np.load(cdir / f"{name}.npz")
                D[h, L] = {k: (z[k].item() if z[k].ndim == 0 else z[k]) for k in z.files if k != "keys"}
                nint_prev = len(z["keys"])
                if L < max_len:
                    seen = np.concatenate([seen, z["keys"]])
                if verbose:
                    print(f"  h{h} L{L}: from checkpoint: x {D[h, L]['nx']:,}, u {D[h, L]['nu']:,}", flush=True)
                continue
            seenT = _key_table(seen)
            if L <= full_len + 1:
                parts = [sets.get(dig) if L < max_len and L <= full_len else sets.ints(dig)]
                nparts = 1
            else:
                nparts = max(1, math.ceil(10 * nint_prev / part_size))
                parts = _parallel_slices(sets, dig, full_len, nparts, int(12 * nint_prev / nparts) + 1024, jobs)
            data, keys, nvals = None, [], 0
            for q, s in enumerate(parts):
                ints = (s.FL & F_INT) != 0
                new = _new_mask(s.R, s.FL, seen, seenT)
                R, F, FL = s.R[new], s.F[new], s.FL[new]
                keys.append(s.R[ints][:, :2].copy())
                nvals += len(s)
                cls = classify(R, F, FL, Bx, Bu, By, pk, pT, min(Bx, BLIST), zmin, Bz)
                c = _compact(R, F, FL, *cls, Bz=Bz, T1b=matveev_bits(Bx, Bu, By), Z1a=z1a_bits(Bx, Bu, By))
                data = c if data is None else _merge(data, c)
                del s, R, F, FL, cls
                if verbose and nparts > 1:
                    print(f"    h{h} L{L} slice {q + 1}/{nparts}: {data['nx']:,} x so far  "
                          f"[{time.perf_counter() - t:.0f}s]", flush=True)
            keys = np.concatenate(keys)
            D[h, L] = data
            nint_prev = len(keys)
            if L < max_len:
                seen = np.concatenate([seen, keys])
            if cdir and L >= 6:
                cdir.mkdir(parents=True, exist_ok=True)
                tmp = cdir / f"{name}.tmp.npz"
                np.savez(tmp, keys=keys, **data)
                os.replace(tmp, cdir / f"{name}.npz")
            if verbose:
                print(f"  h{h} L{L}: {nvals:,} values, {len(keys):,} integers: x {data['nx']:,}, "
                      f"u {data['nu']:,}  [{time.perf_counter() - t:.1f}s]", flush=True)
    return D


def xu_pairs(D: dict) -> dict:
    """W[xkey, ukey]: certified pairs (x ∤ u). Exact pairs exactly (factoring every exact u),
    the rest by `_agg_bad`."""
    from .orderly_engine import _bad_counts, _build_map
    xkeys = sorted(D)
    xs = np.concatenate([D[k]["x_exact"] for k in xkeys] + [np.zeros(0, np.uint64)])
    bits = np.concatenate([np.full(len(D[k]["x_exact"]), U(1) << U(i), np.uint64) for i, k in enumerate(xkeys)]
                          + [np.zeros(0, np.uint64)])
    keys, vals = _build_map(xs, bits)
    maxx = U(xs.max()) if len(xs) else ZERO
    W = {}
    for ukey in xkeys:
        du = D[ukey]
        us = du["u_exact"]
        ex_bad = _bad_counts(us, keys, vals, len(xkeys), maxx) if len(us) and len(xs) else np.zeros(len(xkeys), np.int64)
        Su, Su_ex = _suffix(du["hu"]), _suffix(du["hu_ex"])
        for i, xkey in enumerate(xkeys):
            dx = D[xkey]
            bad = (_agg_bad(dx["hx"], dx["xlo0"], Su, du["uhi"])
                   - _agg_bad(dx["hx_ex"], dx["xlo0_ex"], Su_ex, du["uhi_ex"]) + int(ex_bad[i]))
            W[xkey, ukey] = dx["nx"] * du["nu"] - bad
    return W


def certificate(base: int, pattern, max_len: int, cap: int = 4096, Bx: int | None = None, Bu: int | None = None,
                By: int | None = None, verbose: bool = True, max_height: int = 60, full_len: int = 8,
                jobs: int = 2, level1_slots: bool = True) -> dict:
    """The nested certificate (orderly_base.nested_certificate) with values up to `cap` bits:
    x, u and y up to Bx, Bu, By bits (default: the cap)."""
    from . import orderly_base as ob
    Bx = cap if Bx is None else Bx
    Bu = cap if Bu is None else Bu
    By = cap if By is None else By
    pattern = tuple(pattern)
    t0 = time.perf_counter()
    sets = BigSets(base, cap)
    D = piece_data(sets, pattern, max_len, Bx, Bu, By, verbose, full_len=full_len, jobs=jobs)
    del sets
    t1 = time.perf_counter()
    W = xu_pairs(D)
    t2 = time.perf_counter()
    # level 1 is x^z with z > By (and z >= 80), so that it lies above every single piece value used
    # as y (|y| < 2^By), and E >= 2^80 for Matveev's bound (density.md)
    assert z_height(Bx, By) + math.log2(Bx) + 1 < z_min(By), "level 1 must stay below level 2"
    assert z_min(By) >= matveev_bits(Bx, Bu, By), "level-2 exponents (>= 2^z_min) must decode"
    S = {"x": {k: range(d["nx"]) for k, d in D.items()}, "u": {k: range(d["nu"]) for k, d in D.items()},
         "y": {k: d["y"] for k, d in D.items()}, "z": {k: d["z"] for k, d in D.items()},
         "zbig": {k: d["zbig"] for k, d in D.items()}}
    if level1_slots and all("z1b" in d for d in D.values()):
        # needs 2^(Bx + Z1A) < 2^(2^80): the slot-free level 1 stays below the slotted one
        # x^z (z < 2^Z1A) < 2^(Bx·2^Z1A) must stay below the slotted level 1 (>= 2^(2^T1b))
        assert math.ceil(math.log2(Bx)) + z1a_bits(Bx, Bu, By) < matveev_bits(Bx, Bu, By)
        S["zbig"] = {k: d["z1a"] for k, d in D.items()}
        S["zslot"] = {k: d["z1b"] for k, d in D.items()}
    r = ob.nested_certificate(base, pattern, max_len, max_height=max_height, S=S, W=W)
    r["S"], r["W"] = S, W
    r["params"] = {"cap": cap, "Bx": Bx, "Bu": Bu, "By": By, "z_min": z_min(By), "z_height": z_height(Bx, By),
                   "level1_slots": "zslot" in S}
    r["growth"] = ob.slot_growth(base, len(pattern), S, W)
    r["times"] = (t1 - t0, t2 - t1, time.perf_counter() - t2)
    r["counts"] = {k: {key: (len(v) if hasattr(v, "__len__") else v) for key, v in S[k].items()} for k in S}
    return r


def save_certificate(r: dict, path) -> None:
    """The certificate's inputs (counts per piece, W) and result as JSON, for `recheck`."""
    import json
    key = lambda k: f"{k[0]},{k[1]}"
    out = {"base": r["base"], "pattern": "".join(map(str, r["pattern"])), "max_len": r["max_len"],
           "params": r["params"], "proved": r["proved"], "height": r["height"], "rho": r["rho"],
           "x": {key(k): len(v) for k, v in r["S"]["x"].items()},
           "y": {key(k): v for k, v in r["S"]["y"].items()},
           "zbig": {key(k): v for k, v in r["S"]["zbig"].items()},
           "zslot": {key(k): v for k, v in r["S"].get("zslot", {}).items()},
           "W": {f"{key(a)};{key(b)}": w for (a, b), w in r["W"].items()}}
    Path(path).write_text(json.dumps(out, indent=1) + chr(10), encoding="utf-8")


def recheck(path, max_height: int = 300) -> dict:
    """Rerun only the exact matrix step of a saved certificate (seconds)."""
    import json
    from . import orderly_base as ob
    d = json.loads(Path(path).read_text(encoding="utf-8"))
    k = lambda s: tuple(int(t) for t in s.split(","))
    S = {"x": {k(a): range(n) for a, n in d["x"].items()}, "y": {k(a): n for a, n in d["y"].items()},
         "zbig": {k(a): n for a, n in d["zbig"].items()}}
    if d.get("zslot"):
        S["zslot"] = {k(a): n for a, n in d["zslot"].items()}
    W = {(k(a.split(";")[0]), k(a.split(";")[1])): w for a, w in d["W"].items()}
    return ob.nested_certificate(d["base"], tuple(int(c) for c in d["pattern"]), d["max_len"],
                                 max_height=max_height, S=S, W=W)


def main(argv=None) -> int:
    import argparse
    import sys
    from .orderly_engine import peak_memory_mb
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cert", nargs=2, metavar=("BASE", "PATTERN"))
    ap.add_argument("--save", help="write the certificate's inputs and result to this JSON file")
    ap.add_argument("--recheck", help="rerun the exact matrix step of a saved certificate")
    ap.add_argument("--no-level1-slots", action="store_true", help="level 1 is x^z only")
    ap.add_argument("--max-len", type=int, default=8)
    ap.add_argument("--cap", type=int, default=4096)
    ap.add_argument("--max-height", type=int, default=60)
    ap.add_argument("--full-len", type=int, default=8, help="keep full value sets up to this length; stream longer")
    ap.add_argument("--jobs", type=int, default=2, help="key-space slices of a long piece built at once (threads)")
    args = ap.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    if args.recheck:
        r = recheck(args.recheck, args.max_height)
        print(f"{args.recheck}: lemma {'PROVED at level ' + str(r['height']) if r['proved'] else 'not shown'}, "
              f"radius {r['rho']:.4f}")
        return 0
    b, pat = int(args.cert[0]), [int(c) for c in args.cert[1]]
    t = time.perf_counter()
    r = certificate(b, pat, args.max_len, cap=args.cap, max_height=args.max_height, full_len=args.full_len, jobs=args.jobs,
                    level1_slots=not args.no_level1_slots)
    hist = ", ".join(f"{x:.3f}" for _, x in r["history"])
    print(f"base {b}, pattern {args.cert[1]}, pieces up to {args.max_len} digits, cap {args.cap}: lemma "
          f"{'PROVED at level ' + str(r['height']) if r['proved'] else 'not shown'}; radius {r['rho']:.4f}, "
          f"slot growth {r['growth']:.3f}  [sets {r['times'][0]:.0f}s, x|u {r['times'][1]:.0f}s; total "
          f"{time.perf_counter() - t:.0f}s; peak memory {peak_memory_mb():,.0f} MB]", flush=True)
    print(f"  spectral radius by level (from 2): {hist}")
    if args.save:
        save_certificate(r, args.save)
        print(f"  saved to {args.save}")
    for k in ("x", "u", "y"):
        print(f"  {k}: " + "; ".join(f"h{h} " + str([r['counts'][k][h, L] for L in range(1, args.max_len + 1)])
                                      for h in range(len(pat))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
