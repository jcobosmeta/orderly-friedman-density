"""Compiled affine contexts: the maps T -> U*T + Y that the digits around a hole T make, exactly
(64-bit numerators and denominators). A context is (un, ud, yn, yd, ys): U = un/ud > 0, Y = ±yn/yd
(ys = 1 for negative); (U, Y) and (-U, -Y) are the same context (unary minus), stored with U > 0.

Pre-side steps (c + A, c - A, c * A) give the same maps as post-side steps (A ± c, A * c); post-side
also has A / c. Contexts of [pre][T][post] are built over (i, k) = digits used on each side."""
import sys
import time
import numpy as np
from numba import njit

from .orderly_engine import ONE, ZERO, U, _addsub, _mul, _mul64, ValueSets  # noqa: E402

UN, UD, YN, YD, YS = range(5)


@njit(inline="always")
def _mix(h, v):
    h ^= v + U(0x9E3779B97F4A7C15) + (h << U(6)) + (h >> U(2))
    h *= U(0xBF58476D1CE4E5B9)
    h ^= h >> U(31)
    return h


@njit(inline="always")
def _hash(rec):
    h = U(0x632BE59BD9B4E019)
    for t in range(5):
        h = _mix(h, rec[t])
    return h


@njit
def _new(cap):
    size = 1 << 10
    while 3 * size < 4 * cap + 16:
        size <<= 1
    return np.zeros((max(cap, 16), 5), np.uint64), np.full(size, -1, np.int64)


@njit
def _rehash(R, T, count):
    T2 = np.full(2 * len(T), -1, np.int64)
    mask = U(len(T2) - 1)
    for i in range(count):
        s = _hash(R[i]) & mask
        while T2[s] != -1:
            s = (s + ONE) & mask
        T2[s] = i
    return T2


@njit
def _find(R, T, rec):
    mask = U(len(T) - 1)
    s = _hash(rec) & mask
    while True:
        i = T[s]
        if i == -1:
            return -1
        same = True
        for t in range(5):
            if R[i, t] != rec[t]:
                same = False
                break
        if same:
            return i
        s = (s + ONE) & mask


@njit
def _put(R, T, count, rec):
    mask = U(len(T) - 1)
    s = _hash(rec) & mask
    while True:
        i = T[s]
        if i == -1:
            break
        same = True
        for t in range(5):
            if R[i, t] != rec[t]:
                same = False
                break
        if same:
            return R, T, count
        s = (s + ONE) & mask
    if count == len(R):
        R2 = np.zeros((2 * len(R), 5), np.uint64)
        R2[:count] = R[:count]
        R = R2
    T[s] = count
    for t in range(5):
        R[count, t] = rec[t]
    count += 1
    if 4 * count > 3 * len(T):
        T = _rehash(R, T, count)
    return R, T, count


@njit(inline="always")
def _ge(pa, qa, pb, qb):
    """pa/qa >= pb/qb (nonnegative)."""
    h1, l1 = _mul64(pa, qb)
    h2, l2 = _mul64(pb, qa)
    return h1 > h2 or (h1 == h2 and l1 >= l2)


@njit
def combine(A, cn, cd, div_ok, ints_only, R, T, count, ex_R, ex_T):
    """Every step of every context of A with every value ±c: Y ± c, (U c, Y c), and (U / c, Y / c)
    when div_ok. ints_only: keep only integer U and Y, and skip those in ex (a set to exclude)."""
    rec = np.zeros(5, np.uint64)
    for i in range(len(A)):
        un, ud, yn, yd, ys = A[i, 0], A[i, 1], A[i, 2], A[i, 3], A[i, 4]
        for j in range(len(cn)):
            c, d = cn[j], cd[j]
            # ---- Y + c and Y - c
            if not ints_only or ud == ONE:
                for t in range(2):  # t = 0: +c, t = 1: -c
                    csign = U(t)
                    if ys == csign or yn == ZERO:
                        ok, n, dd = _addsub(yn, yd, c, d, False)
                        sg = csign if yn == ZERO else ys
                    else:
                        ok, n, dd = _addsub(yn, yd, c, d, True)
                        sg = ys if _ge(yn, yd, c, d) else csign
                    if not ok:
                        continue
                    if n == ZERO:
                        sg = ZERO
                        dd = ONE
                    if ints_only and dd != ONE:
                        continue
                    rec[0] = un
                    rec[1] = ud
                    rec[2] = n
                    rec[3] = dd
                    rec[4] = sg
                    if ints_only and _find(ex_R, ex_T, rec) >= 0:
                        continue
                    R, T, count = _put(R, T, count, rec)
            if c == ZERO:
                continue
            # ---- times c, divided by c
            for dv in range(2):
                if dv == 1 and not div_ok:
                    continue
                if dv == 0:
                    ok1, n1, d1 = _mul(un, ud, c, d)
                    ok2, n2, d2 = _mul(yn, yd, c, d)
                else:
                    ok1, n1, d1 = _mul(un, ud, d, c)
                    ok2, n2, d2 = _mul(yn, yd, d, c)
                if not (ok1 and ok2):
                    continue
                if ints_only and (d1 != ONE or d2 != ONE):
                    continue
                rec[0] = n1
                rec[1] = d1
                rec[2] = n2
                rec[3] = d2 if n2 != ZERO else ONE
                rec[4] = ys if n2 != ZERO else ZERO
                if ints_only and _find(ex_R, ex_T, rec) >= 0:
                    continue
                R, T, count = _put(R, T, count, rec)
    return R, T, count


@njit
def table_of(A):
    R, T = _new(len(A) + 16)
    count = 0
    for i in range(len(A)):
        R, T, count = _put(R, T, count, A[i])
    return R[:count].copy(), T


IDENT = np.array([[1, 1, 0, 1, 0]], np.uint64)
EMPTY = np.zeros((0, 5), np.uint64)


class Contexts:
    """Context sets of (pre suffix from phase a, i digits; post from phase g, k digits)."""

    def __init__(self, base, pattern, vsets=None):
        self.base, self.pat, self.P = base, tuple(pattern), len(pattern)
        self.vs = vsets or ValueSets(base)
        self.memo = {}

    def dig(self, ph, n):
        return tuple(self.pat[(ph + t) % self.P] for t in range(n))

    def vals(self, ph, n):
        return self.vs.get(self.dig(ph, n))

    def full(self, a, i, g, k):
        """All contexts (any rationals) of pre = dig(a, i), post = dig(g, k)."""
        key = (a % self.P, i, g % self.P, k)
        if key in self.memo:
            return self.memo[key]
        if i == 0 and k == 0:
            return IDENT
        out = self._build(a, i, g, k, False, EMPTY)
        self.memo[key] = out
        return out

    def _build(self, a, i, g, k, ints_only, exclude):
        R, T = _new(1 << 12)
        count = 0
        exR, exT = table_of(exclude)
        P = self.P
        # last step on the pre side: c = pre[0 : i - j] (the outermost pre digits), rest = (a + i - j, j)
        for j in range(i):
            A = self.full((a + i - j) % P, j, g, k)
            cn, cd = self.vals(a, i - j)
            R, T, count = combine(A, cn, cd, False, ints_only, R, T, count, exR, exT)
        # last step on the post side: c = post[l : k], rest = (a, i; g, l)
        for l in range(k):
            A = self.full(a, i, g, l)
            cn, cd = self.vals((g + l) % P, k - l)
            R, T, count = combine(A, cn, cd, True, ints_only, R, T, count, exR, exT)
        return R[:count].copy()

    def ints(self, a, i, g, k, exclude=EMPTY):
        """Integer contexts (U >= 1 integer, Y integer), minus `exclude`."""
        if i == 0 and k == 0:
            return IDENT.copy()
        if (a % self.P, i, g % self.P, k) in self.memo:
            A = self.memo[a % self.P, i, g % self.P, k]
            A = A[(A[:, UD] == ONE) & (A[:, YD] == ONE)]
            if len(exclude):
                exR, exT = table_of(exclude)
                keep = np.array([_find(exR, exT, A[t]) < 0 for t in range(len(A))], np.bool_)
                A = A[keep]
            return A
        return self._build(a, i, g, k, True, exclude)


def unions(base, pattern, MC, verbose=True, compact_last=False, stream_dir=None):
    """C[h, r, g, m]: integer contexts (U, Y) != (1, 0) of [pre: p digits from h][T][post: m - p from g],
    union over p = r mod P, new for (h, r, g) (not made with fewer digits m)."""
    cx = Contexts(base, pattern)
    P = cx.P
    out = {}
    t0 = time.time()
    for m in range(1, MC + 1):
        # keep full sets for every (a, i, g, k) with i + k = m when m < MC
        for h in range(P):
            for r in range(P):
                for g in range(P):
                    if m == MC and stream_dir is not None:
                        fpath = stream_dir / f'{h}_{r}_{g}_{m}.npy'
                        if fpath.exists():
                            continue
                    seen = [out[h, r, g, mm] for mm in range(1, m)] + [IDENT]  # (m < MC: full rows)
                    seen = np.concatenate(seen) if seen else EMPTY
                    parts = []
                    for p in range(r, m + 1, P):
                        if m < MC:
                            A = cx.full(h, p, g, m - p)
                            A = A[(A[:, UD] == ONE) & (A[:, YD] == ONE)]
                        else:
                            A = cx.ints(h, p, g, m - p)
                        parts.append(A)
                    allc = np.concatenate(parts) if parts else EMPTY
                    # dedupe and drop seen
                    R, T = _new(len(allc) + 16)
                    cnt = 0
                    exR, exT = table_of(seen)
                    for t in range(len(allc)):
                        if _find(exR, exT, allc[t]) < 0:
                            R, T, cnt = _put(R, T, cnt, allc[t])
                    res = R[:cnt].copy()
                    if m == MC and compact_last:
                        res = np.ascontiguousarray(res[:, [0, 2, 4]])  # integers: (U, |Y|, sign of Y)
                    if m == MC and stream_dir is not None:
                        tmp = stream_dir / f'{h}_{r}_{g}_{m}.tmp.npy'
                        np.save(tmp, res)
                        import os
                        os.replace(tmp, fpath)
                        if verbose:
                            print(f'    saved {fpath.name}: {len(res):,} contexts [{time.time()-t0:.0f}s]', flush=True)
                        del res
                    else:
                        out[h, r, g, m] = res
        if verbose:
            tot = sum(len(out[h, r, g, m]) for h in range(P) for r in range(P) for g in range(P) if (h, r, g, m) in out)
            mem = sum(v.nbytes for v in cx.memo.values()) / 1e9
            print(f'  m={m}: {tot:,} new integer contexts; memo {mem:.2f} GB  [{time.time()-t0:.0f}s]', flush=True)
    return out


if __name__ == '__main__':
    base = int(sys.argv[1])
    pat = tuple(int(c) for c in sys.argv[2])
    MC = int(sys.argv[3])
    if len(sys.argv) > 5 and sys.argv[5] == 'stream':
        from pathlib import Path
        sd = Path(sys.argv[4])
        sd.mkdir(parents=True, exist_ok=True)
        C = unions(base, pat, MC, compact_last=True, stream_dir=sd)
        np.savez(sd / f'below_{MC}.npz', **{f'{h}_{r}_{g}_{m}': v for (h, r, g, m), v in C.items()})
        print('done', flush=True)
        sys.exit(0)
    C = unions(base, pat, MC, compact_last=len(sys.argv) > 5)
    for h in range(len(pat)):
        for g in range(len(pat)):
            for r in range(len(pat)):
                print(h, g, r, [len(C[h, r, g, m]) for m in range(1, MC + 1)])
    if len(sys.argv) > 4:
        np.savez_compressed(sys.argv[4], **{f'{h}_{r}_{g}_{m}': v for (h, r, g, m), v in C.items()})
