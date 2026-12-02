"""Second-moment certificate for A080035's density in base b, with affine contexts in every pre-length class:
the tables (counts and intersections) that ctxop / ctxexact turn into the layout and pair operators.

Layouts (objects): nested values  U*x^E + Y  where (U, Y) comes from a context (digits before and after the
tower, pre-length class r = p mod P), or from a u piece then a y piece (class 0), or U from a u piece and
Y = +- a lower-level value (class 0). Equal values force equal chains (x, E, U, Y) level by level
(decoding lemma), so colliding pairs of layouts are counted by a 'pair' operator built from intersections.
Distinct values >= layouts^2 / colliding pairs."""
import json
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np
from numba import njit
from numba.cpython.unsafe.numbers import trailing_zeros

from . import orderly_big as big
from .orderly_engine import _bad_counts, _build_map, _factor, _map_get, piece

KEYS_CKPT = big.CHECKPOINTS.parent / 'orderly_big_keys' / 'v6_b10_c4096_x4096_u4096_y4096'


# ------------------------------------------------------------------ co-occurrence counts

@njit
def _cooc_acc(M, keys, ids):
    """keys sorted; ids the set of each key. Adds min(#a, #b) to M[a, b] for every run of equal keys, where #a is
    the number of the run's records in set a (M[a, a] gets #a). With exact keys (no repeats inside a set) that
    is the number of values in both sets. With keys that may repeat (fingerprints) it is an upper bound on the
    true intersection, and the diagonal is the number of records: the counts can only come out too high."""
    n = len(keys)
    i = 0
    buf = np.zeros(M.shape[0], np.int64)
    cnt = np.zeros(M.shape[0], np.int64)
    while i < n:
        j = i
        while j < n and keys[j] == keys[i]:
            j += 1
        k = 0
        for t in range(i, j):
            s = ids[t]
            dup = False
            for q in range(k):
                if buf[q] == s:
                    cnt[q] += 1
                    dup = True
                    break
            if not dup:
                buf[k] = s
                cnt[k] = 1
                k += 1
        for a in range(k):
            for b in range(k):
                M[buf[a], buf[b]] += min(cnt[a], cnt[b])
        i = j


@njit
def _cooc(keys, ids, nsets):
    M = np.zeros((nsets, nsets), np.int64)
    _cooc_acc(M, keys, ids)
    return M


def cooccurrence(arrays):
    """Intersection sizes of key arrays: exact for exact keys, upper bounds for fingerprint keys (equal values have
    equal keys; repeated keys count with their multiplicity, so the diagonal is the number of records)."""
    keys = np.concatenate([a.astype(np.uint64) for a in arrays] + [np.zeros(0, np.uint64)])
    ids = np.concatenate([np.full(len(a), i, np.int64) for i, a in enumerate(arrays)] + [np.zeros(0, np.int64)])
    order = np.argsort(keys, kind='stable')
    return _cooc(keys[order], ids[order], len(arrays))


# ------------------------------------------------------------------ context keys

def ctx_ids(C, cks):
    """One exact id per distinct context row (every column), the same in every set: the keys for cooccurrence
    and ctx_badpairs. A 64-bit hash of the row is not enough: different contexts can share one, which would
    lose pairs from the intersections and subtract x | U pairs with the wrong U."""
    rows = np.concatenate([C[c] for c in cks] + [np.zeros((0, C[cks[0]].shape[1]), np.uint64)]).astype(np.uint64)
    _, inv = np.unique(rows, axis=0, return_inverse=True)
    inv = inv.reshape(-1).astype(np.uint64)
    offs = np.cumsum([0] + [len(C[c]) for c in cks])
    return [inv[offs[i]:offs[i + 1]] for i in range(len(cks))]


@njit
def _ctx_hash(C):
    out = np.zeros(len(C), np.uint64)
    for i in range(len(C)):
        h = np.uint64(0x9E3779B97F4A7C15)
        for t in (0, 2, 4):
            h ^= C[i, t] + np.uint64(0x632BE59BD9B4E019) + (h << np.uint64(6)) + (h >> np.uint64(2))
            h *= np.uint64(0xBF58476D1CE4E5B9)
            h ^= h >> np.uint64(31)
        out[i] = h
    return out


@njit
def _k1_of(v):
    """K1 key (canonical sign) of nonnegative integers < 2^64, as orderly_big stores them."""
    out = np.zeros(len(v), np.uint64)
    for i in range(len(v)):
        x = v[i] % big.N1
        a = big._to_mont(x, big.N1, big.NI1, big.R21)
        if a != np.uint64(0) and a > big.N1 - a:
            a = big.N1 - a
        out[i] = a
    return out


# ------------------------------------------------------------------ x | U inside pairs

@njit
def _badpair(hs, us, ids, mkeys, mvals, maxx, npieces, nsets):
    """BP[pA, pB, a, b] = #{(x, c): x exact in x pieces pA and pB, value c in sets a and b, x | U(c)}."""
    BP = np.zeros((npieces, npieces, nsets, nsets), np.int32)
    ps = np.empty(64, np.uint64)
    es = np.empty(64, np.int64)
    divs = np.empty(1 << 17, np.uint64)
    mem = np.zeros(nsets, np.int64)
    bl = np.zeros(64, np.int64)
    n = len(hs)
    i = 0
    while i < n:
        j = i
        while j < n and hs[j] == hs[i]:
            j += 1
        k = 0
        for t in range(i, j):
            s = ids[t]
            dup = False
            for q in range(k):
                if mem[q] == s:
                    dup = True
                    break
            if not dup:
                mem[k] = s
                k += 1
        u = us[i]
        if u > np.uint64(1):
            kk = _factor(u, ps, es)
            nd = 1
            divs[0] = np.uint64(1)
            for t in range(kk):
                p = ps[t]
                cur = nd
                pk = np.uint64(1)
                for _ in range(es[t]):
                    pk *= p
                    for jj in range(cur):
                        divs[nd] = divs[jj] * pk
                        nd += 1
            for jj in range(1, nd):
                dv = divs[jj]
                if dv > maxx:
                    continue
                m = _map_get(mkeys, mvals, dv)
                nb = 0
                while m != np.uint64(0):
                    bl[nb] = np.int64(trailing_zeros(m))
                    nb += 1
                    m &= m - np.uint64(1)
                for x1 in range(nb):
                    for x2 in range(nb):
                        for a in range(k):
                            for b in range(k):
                                BP[bl[x1], bl[x2], mem[a], mem[b]] += 1
        i = j
    return BP


def _xmap(pieces, xex):
    xs = np.concatenate([xex[p] for p in pieces] + [np.zeros(0, np.uint64)]).astype(np.uint64)
    bits = np.concatenate([np.full(len(xex[p]), np.uint64(1) << np.uint64(i), np.uint64) for i, p in enumerate(pieces)]
                          + [np.zeros(0, np.uint64)])
    assert len(pieces) <= 64
    mkeys, mvals = _build_map(xs, bits)
    maxx = np.uint64(xs.max()) if len(xs) else np.uint64(0)
    return mkeys, mvals, maxx


def ctx_badpairs(C, cks, pieces, xex):
    hs, us, ids = [], [], []
    exact = ctx_ids(C, cks)
    for i, c in enumerate(cks):
        A = C[c]
        hs.append(exact[i])
        us.append(A[:, 0].astype(np.uint64))
        ids.append(np.full(len(A), i, np.int64))
    hs, us, ids = np.concatenate(hs), np.concatenate(us), np.concatenate(ids)
    o = np.argsort(hs, kind='stable')
    mkeys, mvals, maxx = _xmap(pieces, xex)
    return _badpair(hs[o], us[o], ids[o], mkeys, mvals, maxx, len(pieces), len(cks))


def u_badpairs(uex, pieces, xex):
    """BPu[pA, pB, uA, uB] = #{(x, u): x exact in x pieces pA and pB, u exact in u pieces uA and uB, x | u}."""
    arrs = [uex.get(p, np.zeros(0, np.uint64)).astype(np.uint64) for p in pieces]
    hs = np.concatenate(arrs + [np.zeros(0, np.uint64)])
    ids = np.concatenate([np.full(len(a), i, np.int64) for i, a in enumerate(arrs)] + [np.zeros(0, np.int64)])
    o = np.argsort(hs, kind='stable')
    mkeys, mvals, maxx = _xmap(pieces, xex)
    return _badpair(hs[o], hs[o], ids[o], mkeys, mvals, maxx, len(pieces), len(pieces))


# ------------------------------------------------------------------ x | U for single layouts (contexts)

def u_classes(us):
    """Suffix sums of the capped valuation classes of exact U, and sorted upper bounds on log2 U."""
    us = us.astype(np.uint64)
    v = np.zeros((len(us), 4), np.int64)
    for t, pr in enumerate((2, 3, 5, 7)):
        x = us.copy()
        for _ in range(int(big.VCAP[t])):
            m = (x % np.uint64(pr)) == 0
            v[m, t] += 1
            x[m] //= np.uint64(pr)
    hu = np.bincount(big._code(v), minlength=big.NCLS)
    Uhi = np.sort(np.log2(np.maximum(us, 1).astype(np.float64)) + 1e-6).astype(np.float32)
    return big._suffix(hu), Uhi


def inexact_lo(d):
    """LO bounds of the class-0 x that are not exact (multiset difference xlo0 - xlo0_ex), sorted."""
    a, b = np.sort(d['xlo0']), np.sort(d['xlo0_ex'])
    if not len(b):
        return a
    # remove one copy of a for each element of b: rank within equal values
    va, ia = np.unique(a, return_inverse=True)
    ca = np.bincount(ia, minlength=len(va))
    vb, cb = np.unique(b, return_counts=True)
    pos = np.searchsorted(va, vb)
    assert np.all(va[pos] == vb)
    ca[pos] -= cb
    assert np.all(ca >= 0)
    return np.repeat(va, ca).astype(np.float32)


def piece_extras(pattern, pieces):
    """Per piece: the x valuation classes (hx, hx_ex, xlo0, xlo0_ex) and the exact u, from the key run's
    checkpoints (L >= 6) or recomputed."""
    sets = big.BigSets(10, 4096)
    pk_ = big.power_keys(min(4096, big.BLIST))
    pT = big._key_table(pk_)
    out = {}
    for ph in sorted({p[0] for p in pieces}):
        seen = np.zeros((0, 2), np.uint64)
        for L in sorted(p[1] for p in pieces if p[0] == ph):
            dig = piece(pattern, ph, L)
            f = KEYS_CKPT / (''.join(map(str, dig)) + '.npz')
            if f.exists():
                z = np.load(f)
                out[ph, L] = {k: z[k] for k in ('hx', 'hx_ex', 'xlo0', 'xlo0_ex', 'u_exact')}
                seen = np.concatenate([seen, z['keys']])
                continue
            s = sets.get(dig)
            ints = (s.FL & big.F_INT) != 0
            new = big._new_mask(s.R, s.FL, seen, big._key_table(seen))
            R, F, FL = s.R[new], s.F[new], s.FL[new]
            seen = np.concatenate([seen, s.R[ints][:, :2]])
            cls = big.classify(R, F, FL, 4096, 4096, 4096, pk_, pT, min(4096, big.BLIST),
                               big.z_min(4096), big.z_height(4096, 4096))
            c = big._compact(R, F, FL, *cls)
            out[ph, L] = {k: c[k] for k in ('hx', 'hx_ex', 'xlo0', 'xlo0_ex', 'u_exact')}
    return out


def _member(q, arr):
    """q in arr, for a sorted array arr."""
    if not len(arr):
        return np.zeros(len(q), np.bool_)
    i = np.searchsorted(arr, q)
    i[i == len(arr)] = 0
    return arr[i] == q


# ------------------------------------------------------------------ loading and tables

def pk(s):
    return tuple(int(t) for t in s.split(','))


def piece_name(pattern, h, L):
    return ''.join(str(pattern[(h + i) % len(pattern)]) for i in range(L))


def build_tables(keydir, pattern, ML, MC, ctxfile, verbose=True, with_u0=True):
    t0 = time.time()
    P = len(pattern)
    keydir = Path(keydir)
    S = json.loads((keydir / 'counts.json').read_text())
    cnt = {k: {pk(a): v for a, v in S[k].items()} for k in ('x', 'u', 'y', 'zbig', 'zslot')}
    W = {(pk(a.split(';')[0]), pk(a.split(';')[1])): v for a, v in S['W'].items()}
    pieces = sorted(p for p in cnt['x'] if p[1] <= ML)
    z = np.load(ctxfile)
    C = {}
    for name in z.files:
        h, r, g, m = (int(t) for t in name.split('_'))
        if m <= MC:
            A = z[name]
            if A.shape[1] == 3:  # compact integer contexts (U, |Y|, sign)
                B = np.ones((len(A), 5), np.uint64)
                B[:, 0], B[:, 2], B[:, 4] = A[:, 0], A[:, 1], A[:, 2]
                A = B
            C[h, r, g, m] = A
    if with_u0:
        # U-only contexts (Y = 0) of every class, usable before a nested y: extra sets (h, r, g, m, 0)
        for (h, r, g, m) in list(C):
            A = C[h, r, g, m]
            A0 = A[A[:, 2] == 0]
            if len(A0):
                C[h, r, g, m, 0] = A0
    xe = np.load(keydir / 'x_exact.npz')
    xex = {pk(n.replace('_', ',')): xe[n] for n in xe.files}
    K = {}
    for p in pieces:
        zz = np.load(keydir / (piece_name(pattern, *p) + '.npz'))
        K[p] = {k: zz[k] for k in zz.files}
    pidx = {p: i for i, p in enumerate(pieces)}
    I = {cls: cooccurrence([K[p][cls] for p in pieces]) for cls in ('x', 'u', 'y', 'za', 'zb')}
    if verbose:
        print(f'  piece intersections [{time.time()-t0:.0f}s]', flush=True)
    cks = sorted(C, key=lambda c: (len(c), c))
    cidx = {c: i for i, c in enumerate(cks)}
    CC = cooccurrence(ctx_ids(C, cks))
    if verbose:
        print(f'  context intersections ({sum(len(v) for v in C.values()):,} contexts) [{time.time()-t0:.0f}s]', flush=True)
    # contexts vs combos: (ctx set, u piece or None, y piece or None) -> #contexts with U in u piece, Y in y piece
    CUY = {}
    for c in cks:
        A = C[c]
        U, Y = A[:, 0], A[:, 2]
        ku, ky = _k1_of(U), _k1_of(Y)
        inU = {p: _member(ku, K[p]['u']) for p in pieces}
        inY = {p: _member(ky, K[p]['y']) & (Y != 0) for p in pieces}
        y0, u1 = Y == 0, U == 1
        for pu in pieces:
            if not inU[pu].any():
                continue
            n = int((inU[pu] & y0).sum())
            if n:
                CUY[c, pu, None] = n
            for py in pieces:
                if py[0] == (pu[0] + pu[1]) % P:
                    n = int((inU[pu] & inY[py]).sum())
                    if n:
                        CUY[c, pu, py] = n
        for py in pieces:
            n = int((u1 & inY[py]).sum())
            if n:
                CUY[c, None, py] = n
    if verbose:
        print(f'  context-combo overlaps [{time.time()-t0:.0f}s]', flush=True)
    extra = piece_extras(pattern, pieces)
    mkeys, mvals, maxx = _xmap(pieces, xex)
    lo_in = {p: inexact_lo(extra[p]) for p in pieces}
    hx_in = {p: extra[p]['hx'] - extra[p]['hx_ex'] for p in pieces}
    BAD = {}
    for c in cks:
        us = C[c][:, 0].astype(np.uint64)
        b = _bad_counts(us, mkeys, mvals, len(pieces), maxx) if len(us) and maxx else np.zeros(len(pieces), np.int64)
        # an x kept only by fingerprint: x does not divide U when a valuation class or the size says so,
        # otherwise the pair counts as bad
        Su, Uhi = u_classes(us)
        for i, p in enumerate(pieces):
            BAD[p, c] = int(b[i]) + big._agg_bad(hx_in[p], lo_in[p], Su, Uhi)
    if verbose:
        print(f'  x | U for contexts [{time.time()-t0:.0f}s]', flush=True)
    BP = ctx_badpairs(C, cks, pieces, xex)
    BPu = u_badpairs({p: extra[p]['u_exact'] for p in pieces}, pieces, xex)
    if verbose:
        print(f'  x | U inside pairs [{time.time()-t0:.0f}s]', flush=True)
    return dict(P=P, ML=ML, MC=MC, pieces=pieces, pidx=pidx, cnt=cnt, W=W, C={c: len(C[c]) for c in cks},
                cks=cks, cidx=cidx, I=I, CC=CC, CUY=CUY, BAD=BAD, BP=BP, BPu=BPu)


# ------------------------------------------------------------------ low-memory build (every step saved)

import pickle  # noqa: E402

CLASSES = ('x', 'u', 'y', 'za', 'zb')
T0 = time.time()


def log(msg):
    print(f'  {msg} [{time.time() - T0:.0f}s]', flush=True)


@njit
def _merge_count(a, b):
    """#common values of two sorted arrays without repeats."""
    i = j = n = 0
    while i < len(a) and j < len(b):
        if a[i] < b[j]:
            i += 1
        elif a[i] > b[j]:
            j += 1
        else:
            n += 1
            i += 1
            j += 1
    return n


@njit
def _mark(q, rows, arr, bits, bit):
    """q sorted (keys of context rows `rows`), arr sorted: set `bit` in bits[row] for every q found in arr."""
    i = j = 0
    while i < len(q) and j < len(arr):
        if q[i] < arr[j]:
            i += 1
        elif q[i] > arr[j]:
            j += 1
        else:
            v = q[i]
            while i < len(q) and q[i] == v:
                bits[rows[i]] |= bit
                i += 1
    return bits


@njit
def _cuy(setid, ubits, ybits, y0, u1, nsets, npieces):
    """Counts per (ctx set, u piece, y piece); index npieces stands for 'none'."""
    M = np.zeros((nsets, npieces + 1, npieces + 1), np.int64)
    one = np.uint64(1)
    for r in range(len(setid)):
        s = setid[r]
        ub, yb = ubits[r], ybits[r]
        if ub:
            for pu in range(npieces):
                if (ub >> np.uint64(pu)) & one:
                    if y0[r]:
                        M[s, pu, npieces] += 1
                    if yb:
                        for py in range(npieces):
                            if (yb >> np.uint64(py)) & one:
                                M[s, pu, py] += 1
        if u1[r] and yb:
            for py in range(npieces):
                if (yb >> np.uint64(py)) & one:
                    M[s, npieces, py] += 1
    return M


def main():
    keydir, pattern, ML, MC, ctxfile, out = Path(sys.argv[1]), tuple(int(c) for c in sys.argv[2]), \
        int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], Path(sys.argv[6])
    out.mkdir(parents=True, exist_ok=True)
    P = len(pattern)
    S = json.loads((keydir / 'counts.json').read_text())
    cnt = {k: {pk(a): v for a, v in S[k].items()} for k in ('x', 'u', 'y', 'zbig', 'zslot')}
    W = {(pk(a.split(';')[0]), pk(a.split(';')[1])): v for a, v in S['W'].items()}
    pieces = sorted(p for p in cnt['x'] if p[1] <= ML)
    pidx = {p: i for i, p in enumerate(pieces)}
    npy = keydir / 'npy'
    npy.mkdir(exist_ok=True)

    # 1. one .npy per (piece, class), so each can be memory-mapped
    for p in pieces:
        name = piece_name(pattern, *p)
        if all((npy / f'{name}_{c}.npy').exists() for c in CLASSES):
            continue
        z = np.load(keydir / f'{name}.npz')
        for c in CLASSES:
            a = z[c]
            assert np.all(a[1:] > a[:-1]), (name, c)  # sorted, no repeats
            np.save(npy / f'{name}_{c}.npy', a)
            del a
        del z
    log('key arrays split')

    def mm(p, c):
        return np.load(npy / f'{piece_name(pattern, *p)}_{c}.npy', mmap_mode='r')

    # 2. piece intersections, one class at a time: the bigger array in memory, the smaller read from disk
    f = out / 'I.npz'
    if f.exists():
        I = dict(np.load(f))
    else:
        I = {}
        order = sorted(pieces, key=lambda p: cnt['u'][p])
        for c in CLASSES:
            M = np.zeros((len(pieces), len(pieces)), np.int64)
            for ia, a in enumerate(order):
                A = np.array(mm(a, c))
                M[pidx[a], pidx[a]] = len(A)
                for b in order[:ia]:
                    n = _merge_count(A, np.asarray(mm(b, c)))
                    M[pidx[a], pidx[b]] = M[pidx[b], pidx[a]] = n
                del A
            I[c] = M
            log(f'intersections {c}')
        np.savez(f, **I)

    # 3. contexts (and the U-only ones, Y = 0, used before a nested y)
    z = np.load(ctxfile)
    C = {}
    for name in z.files:
        h, r, g, m = (int(t) for t in name.split('_'))
        if m <= MC:
            A = z[name]
            if A.shape[1] == 3:
                B = np.ones((len(A), 5), np.uint64)
                B[:, 0], B[:, 2], B[:, 4] = A[:, 0], A[:, 1], A[:, 2]
                A = B
            C[h, r, g, m] = A
    del z
    for (h, r, g, m) in list(C):
        A = C[h, r, g, m]
        A0 = A[A[:, 2] == 0]
        if len(A0):
            C[h, r, g, m, 0] = A0
    cks = sorted(C, key=lambda c: (len(c), c))
    cidx = {c: i for i, c in enumerate(cks)}
    f = out / 'CC.npy'
    if f.exists():
        CC = np.load(f)
    else:
        CC = cooccurrence(ctx_ids(C, cks))
        np.save(f, CC)
    log(f'context intersections ({sum(len(C[c]) for c in cks if len(c) == 4):,} contexts)')

    # 4. contexts vs (u piece, y piece): membership bits, one sweep per piece
    f = out / 'CUY.pkl'
    if f.exists():
        CUY = pickle.load(open(f, 'rb'))
    else:
        U = np.concatenate([C[c][:, 0] for c in cks])
        Y = np.concatenate([C[c][:, 2] for c in cks])
        setid = np.concatenate([np.full(len(C[c]), i, np.int64) for i, c in enumerate(cks)])
        assert len(pieces) <= 64
        ubits = np.zeros(len(U), np.uint64)
        ybits = np.zeros(len(U), np.uint64)
        for vals, cls, bits in ((U, 'u', ubits), (Y, 'y', ybits)):
            k = _k1_of(vals)
            o = np.argsort(k, kind='stable')
            ks = k[o]
            del k
            for p in pieces:
                _mark(ks, o, np.asarray(mm(p, cls)), bits, np.uint64(1) << np.uint64(pidx[p]))
            del ks, o
        ybits[Y == 0] = 0
        M = _cuy(setid, ubits, ybits, Y == 0, U == 1, len(cks), len(pieces))
        del U, Y, setid, ubits, ybits
        CUY = {}
        none = len(pieces)
        for ci, c in enumerate(cks):
            for iu, iy in np.argwhere(M[ci]):
                pu = pieces[iu] if iu < none else None
                py = pieces[iy] if iy < none else None
                if pu is not None and py is not None and py[0] != (pu[0] + pu[1]) % P:
                    continue
                CUY[c, pu, py] = int(M[ci, iu, iy])
        del M
        pickle.dump(CUY, open(f, 'wb'))
    log('context-combo overlaps')

    # 5. x | U for single layouts (exact x by factoring; fingerprint-only x by classes and sizes)
    extra = piece_extras(pattern, pieces)
    xe = np.load(keydir / 'x_exact.npz')
    xex = {pk(n.replace('_', ',')): xe[n] for n in xe.files}
    del xe
    f = out / 'BAD.pkl'
    if f.exists():
        BAD = pickle.load(open(f, 'rb'))
    else:
        mkeys, mvals, maxx = _xmap(pieces, xex)
        lo_in = {p: inexact_lo(extra[p]) for p in pieces}
        hx_in = {p: extra[p]['hx'] - extra[p]['hx_ex'] for p in pieces}
        BAD = {}
        for c in cks:
            us = C[c][:, 0].astype(np.uint64)
            b = _bad_counts(us, mkeys, mvals, len(pieces), maxx) if len(us) else np.zeros(len(pieces), np.int64)
            Su, Uhi = u_classes(us)
            for i, p in enumerate(pieces):
                BAD[p, c] = int(b[i]) + big._agg_bad(hx_in[p], lo_in[p], Su, Uhi)
        del mkeys, mvals
        pickle.dump(BAD, open(f, 'wb'))
    log('x | U for contexts')

    # 6. x | U inside pairs
    f = out / 'BP.npy'
    if f.exists():
        BP = np.load(f)
    else:
        BP = ctx_badpairs(C, cks, pieces, xex)
        np.save(f, BP)
    log('x | U inside context pairs')
    f = out / 'BPu.npy'
    if f.exists():
        BPu = np.load(f)
    else:
        BPu = u_badpairs({p: extra[p]['u_exact'] for p in pieces}, pieces, xex)
        np.save(f, BPu)
    log('x | u inside u-piece pairs')

    T = dict(P=P, ML=ML, MC=MC, pieces=pieces, pidx=pidx, cnt=cnt, W=W, C={c: len(C[c]) for c in cks},
             cks=cks, cidx=cidx, I=I, CC=CC, CUY=CUY, BAD=BAD, BP=BP, BPu=BPu)
    pickle.dump(T, open(out / 'tables.pkl', 'wb'))
    log(f'saved {out / "tables.pkl"}')


if __name__ == '__main__':
    main()
