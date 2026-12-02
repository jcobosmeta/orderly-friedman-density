"""ctx_tables for many contexts (8 digits and up): the context sets stay on disk and every pass over them
goes bucket by bucket (by a hash of the context, or by the key of U or Y), so memory doesn't grow with the
number of contexts. Every step saves its result in OUT and is skipped when rerun. The piece intersections
(I.npz) and the x | u pairs of u pieces (BPu.npy) don't depend on the contexts: they are copied from REUSE,
or computed when REUSE is 'none' (needed for new piece lengths).

Pieces longer than 10 digits (friedman/ctx_pieces_big.py) come from KEYDIR/counts_L<L>.json and their checkpoints;
their x | u counts W are computed here (W_new.json).

Usage: python -m friedman.ctx_tables_big KEYDIR PATTERN ML MC CTX_BELOW.npz CTX_LAST_DIR REUSE_DIR|none OUT
(contexts up to MC - 1 digits from the npz, those of exactly MC digits from CTX_LAST_DIR/h_r_g_MC.npy)."""
import json
import os
import pickle
import shutil
import sys
import time
from pathlib import Path

import numpy as np
from numba import njit
from numba.cpython.unsafe.numbers import trailing_zeros

from . import ctx_tables as ct
from . import orderly_big as big
from .orderly_engine import _bad_counts, _factor, _map_get

NB = 16  # buckets
T0 = time.time()


def log(msg):
    print(f'  {msg} [{time.time() - T0:.0f}s]', flush=True)


def exact_groups(A):
    """Rows (hash, U, |Y|, sign, set id) of one bucket, sorted by the whole context; gid numbers the distinct
    contexts in order (the exact key for ct._cooc_acc and _badpair_acc). Also returns how many pairs of
    neighbouring distinct contexts share a hash (0 when the hash happens to be one-to-one on the data)."""
    o = np.lexsort((A[:, 3], A[:, 2], A[:, 1], A[:, 0]))
    A = A[o]
    if not len(A):
        return A, np.zeros(0, np.uint64), 0
    new = np.ones(len(A), bool)
    new[1:] = (A[1:, :4] != A[:-1, :4]).any(axis=1)
    gid = (np.cumsum(new) - 1).astype(np.uint64)
    same_h = np.zeros(len(A), bool)
    same_h[1:] = A[1:, 0] == A[:-1, 0]
    return A, gid, int((new & same_h).sum())


@njit
def _hash3(C):
    """Hash of a compact integer context (U, |Y|, sign): the same as ctx_tables._ctx_hash on (U, ., |Y|, ., sign)."""
    out = np.zeros(len(C), np.uint64)
    for i in range(len(C)):
        h = np.uint64(0x9E3779B97F4A7C15)
        for t in range(3):
            h ^= C[i, t] + np.uint64(0x632BE59BD9B4E019) + (h << np.uint64(6)) + (h >> np.uint64(2))
            h *= np.uint64(0xBF58476D1CE4E5B9)
            h ^= h >> np.uint64(31)
        out[i] = h
    return out


@njit
def _badpair_acc(BP, hs, us, ids, mkeys, mvals, maxx):
    """ctx_tables._badpair, accumulating into BP."""
    ps = np.empty(64, np.uint64)
    es = np.empty(64, np.int64)
    divs = np.empty(1 << 17, np.uint64)
    mem = np.zeros(BP.shape[2], np.int64)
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


@njit
def _mark32(q, rows, arr, bits, bit):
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


@njit
def _cuy_acc(M, s, ubits, ybits, y0, u1, npieces):
    one = np.uint64(1)
    for r in range(len(ubits)):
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


# ------------------------------------------------------------------ pieces past 10 digits

_SHORT = {}


def piece_ckpt(pattern, p):
    """A piece's summary (orderly_big._compact fields): its checkpoint, or recomputed for short pieces
    (orderly_big checkpoints L >= 6 only), as ct.piece_extras does."""
    from .ctx_pieces_big import ckpt_dir
    f = ckpt_dir(10) / f'{ct.piece_name(pattern, *p)}.npz'
    if f.exists():
        return np.load(f)
    if p not in _SHORT:
        sets = big.BigSets(10, 4096)
        pk_ = big.power_keys(min(4096, big.BLIST))
        pT = big._key_table(pk_)
        seen = np.zeros((0, 2), np.uint64)
        for L in range(1, p[1] + 1):
            s = sets.get(ct.piece(pattern, p[0], L))
            ints = (s.FL & big.F_INT) != 0
            new = big._new_mask(s.R, s.FL, seen, big._key_table(seen))
            R, F, FL = s.R[new], s.F[new], s.FL[new]
            seen = np.concatenate([seen, s.R[ints][:, :2]])
            cls = big.classify(R, F, FL, 4096, 4096, 4096, pk_, pT, min(4096, big.BLIST),
                               big.z_min(4096), big.z_height(4096, 4096))
            c = big._compact(R, F, FL, *cls, Bz=big.z_height(4096, 4096), T1b=big.matveev_bits(4096, 4096, 4096),
                             Z1a=big.z1a_bits(4096, 4096, 4096))
            _SHORT[p[0], L] = {k: np.asarray(v) for k, v in c.items()}
    return _SHORT[p]


def load_counts(keydir):
    """counts.json (pieces from friedman/ctx_pieces.py) with the longer pieces of counts_L<L>.json added."""
    S = json.loads((keydir / 'counts.json').read_text())
    for f in sorted(keydir.glob('counts_L*.json')):
        for k, d in json.loads(f.read_text()).items():
            for a, b in (('x', 'nx'), ('u', 'nu'), ('y', 'y'), ('zbig', 'z1a'), ('zslot', 'z1b')):
                S[a][k] = d[b]
    return S


def x_exact_all(keydir, pattern, pieces):
    xe = np.load(keydir / 'x_exact.npz')
    out = {}
    for p in pieces:
        n = f'{p[0]}_{p[1]}'
        out[p] = xe[n] if n in xe.files else piece_ckpt(pattern, p)['x_exact']
    return out


def missing_w(pattern, pieces, W, xex, out):
    """W[x piece, u piece] (certified pairs, x not dividing u) for the pairs counts.json lacks, as
    orderly_big.xu_pairs: exact pairs exactly, the rest by _agg_bad. Cached in OUT/W_new.json."""
    f = out / 'W_new.json'
    if f.exists():
        return {(ct.pk(a.split(';')[0]), ct.pk(a.split(';')[1])): v for a, v in json.loads(f.read_text()).items()}
    need = [(a, b) for a in pieces for b in pieces if (a, b) not in W]
    Wn = {}
    if need:
        xs = {}
        for a in sorted({a for a, _ in need}):
            z = piece_ckpt(pattern, a)
            xs[a] = {k: (z[k].item() if z[k].ndim == 0 else z[k]) for k in ('nx', 'hx', 'hx_ex', 'xlo0', 'xlo0_ex')}
        mkeys, mvals, maxx = ct._xmap(pieces, xex)
        pidx = {p: i for i, p in enumerate(pieces)}
        for b in sorted({b for _, b in need}):
            z = piece_ckpt(pattern, b)
            du = {k: (z[k].item() if z[k].ndim == 0 else z[k]) for k in ('nu', 'u_exact', 'hu', 'hu_ex', 'uhi', 'uhi_ex')}
            us = du['u_exact']
            ex_bad = _bad_counts(us, mkeys, mvals, len(pieces), maxx) if len(us) else np.zeros(len(pieces), np.int64)
            Su, Su_ex = big._suffix(du['hu']), big._suffix(du['hu_ex'])
            for a in [a for a, bb in need if bb == b]:
                dx = xs[a]
                bad = (big._agg_bad(dx['hx'], dx['xlo0'], Su, du['uhi'])
                       - big._agg_bad(dx['hx_ex'], dx['xlo0_ex'], Su_ex, du['uhi_ex']) + int(ex_bad[pidx[a]]))
                Wn[a, b] = int(dx['nx'] * du['nu'] - bad)
            del du, us
            log(f'  W for u piece {b}')
    f.write_text(json.dumps({f'{a[0]},{a[1]};{b[0]},{b[1]}': v for (a, b), v in Wn.items()}))
    return Wn


def piece_intersections(npy, pattern, pieces, cnt):
    """I[class][a, b] = shared keys of pieces a and b (as ctx_tables): the bigger array in memory."""
    pidx = {p: i for i, p in enumerate(pieces)}

    def mm(p, c):
        return np.load(npy / f'{ct.piece_name(pattern, *p)}_{c}.npy', mmap_mode='r')
    I = {}
    order = sorted(pieces, key=lambda p: cnt['u'][p])
    for c in ct.CLASSES:
        M = np.zeros((len(pieces), len(pieces)), np.int64)
        for ia, a in enumerate(order):
            A = np.array(mm(a, c))
            M[pidx[a], pidx[a]] = len(A)
            for b in order[:ia]:
                n = ct._merge_count(A, np.asarray(mm(b, c)))
                M[pidx[a], pidx[b]] = M[pidx[b], pidx[a]] = n
            del A
        I[c] = M
        log(f'intersections {c}')
    return I


class Sets:
    """The context sets, compact (U, |Y|, sign of Y), loaded on demand; U-only subsets (Y = 0) kept in memory."""

    def __init__(self, below, lastdir, MC):
        z = np.load(below)
        self.small = {}
        for name in z.files:
            h, r, g, m = (int(t) for t in name.split('_'))
            A = z[name]
            if A.shape[1] == 5:
                A = np.ascontiguousarray(A[:, [0, 2, 4]])
            if m < MC:
                self.small[h, r, g, m] = A
        self.lastdir, self.MC = Path(lastdir), MC
        self.last = sorted(tuple(int(t) for t in f.stem.split('_')) for f in self.lastdir.glob(f'*_{MC}.npy'))
        assert len(self.last) == 27, f'{len(self.last)} sets of {MC} digits'
        base = sorted(self.small) + self.last
        self.u0 = {}
        for c in base:
            A = self.get(c)
            A0 = A[A[:, 1] == 0]
            if len(A0):
                self.u0[c + (0,)] = np.ascontiguousarray(A0)
        self.keys = sorted(base + list(self.u0), key=lambda c: (len(c), c))

    def get(self, c):
        if len(c) == 5:
            return self.u0[c]
        if c in self.small:
            return self.small[c]
        return np.load(self.lastdir / f'{c[0]}_{c[1]}_{c[2]}_{c[3]}.npy')

    def size(self, c):
        if len(c) == 5 or c in self.small:
            return len(self.get(c))
        return int(np.load(self.lastdir / f'{c[0]}_{c[1]}_{c[2]}_{c[3]}.npy', mmap_mode='r').shape[0])


def main():
    keydir, pattern, ML, MC = Path(sys.argv[1]), tuple(int(c) for c in sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    below, lastdir, reuse, out = sys.argv[5], sys.argv[6], Path(sys.argv[7]), Path(sys.argv[8])
    out.mkdir(parents=True, exist_ok=True)
    P = len(pattern)
    S = load_counts(keydir)
    cnt = {k: {ct.pk(a): v for a, v in S[k].items()} for k in ('x', 'u', 'y', 'zbig', 'zslot')}
    W = {(ct.pk(a.split(';')[0]), ct.pk(a.split(';')[1])): v for a, v in S['W'].items()}
    pieces = sorted(p for p in cnt['x'] if p[1] <= ML)
    pidx = {p: i for i, p in enumerate(pieces)}
    npy = keydir / 'npy'
    xex = x_exact_all(keydir, pattern, pieces)
    W.update(missing_w(pattern, pieces, W, xex, out))
    log('x | u counts W')
    extra = ct.piece_extras(pattern, pieces)
    log('piece classes')
    if str(reuse) != 'none':
        for f in ('I.npz', 'BPu.npy'):
            if not (out / f).exists():
                shutil.copy(reuse / f, out / f)
    if not (out / 'I.npz').exists():
        np.savez(out / 'I.npz', **piece_intersections(npy, pattern, pieces, cnt))
    I = dict(np.load(out / 'I.npz'))
    if not (out / 'BPu.npy').exists():
        np.save(out / 'BPu.npy', ct.u_badpairs({p: extra[p]['u_exact'] for p in pieces}, pieces, xex))
    BPu = np.load(out / 'BPu.npy')
    log('piece intersections and x | u inside u-piece pairs')
    sets = Sets(below, lastdir, MC)
    cks = sets.keys
    cidx = {c: i for i, c in enumerate(cks)}
    sizes = {c: sets.size(c) for c in cks}
    log(f'{len(cks)} context sets, {sum(sizes[c] for c in cks if len(c) == 4):,} contexts')

    # 1. partition every context by hash bucket: (hash, U, |Y|, sign, set id) per bucket, on disk. The hash only
    # spreads contexts over buckets; inside a bucket they are grouped by the whole context (exact)
    bdir = out / 'buckets_exact'
    if not (bdir / 'done').exists():
        bdir.mkdir(exist_ok=True)
        parts = {b: [] for b in range(NB)}
        for i, c in enumerate(cks):
            A = sets.get(c)
            h = _hash3(A)
            b = (h >> np.uint64(60)).astype(np.int64) % NB
            for k in range(NB):
                m = b == k
                if m.any():
                    np.save(bdir / f'{k}_{i}.npy', np.column_stack([h[m], A[m], np.full(int(m.sum()), i, np.uint64)]))
            del A, h, b
        (bdir / 'done').write_text('ok')
    log('contexts partitioned by hash')

    def bucket(k):
        fs = sorted(bdir.glob(f'{k}_*.npy'))
        A = np.concatenate([np.load(f) for f in fs]) if fs else np.zeros((0, 5), np.uint64)
        return exact_groups(A)

    # 2. context intersections
    f = out / 'CC.npy'
    if f.exists():
        CC = np.load(f)
    else:
        CC = np.zeros((len(cks), len(cks)), np.int64)
        shared = 0
        for k in range(NB):
            A, gid, sh = bucket(k)
            ct._cooc_acc(CC, gid, A[:, 4].astype(np.int64))
            shared += sh
            del A, gid
        np.save(f, CC)
        log(f'distinct contexts sharing a hash: {shared} (grouped exactly, so harmless)')
    log('context intersections')

    # 3. contexts vs (u piece, y piece): bits per row (rows in set order), by key-range buckets
    f = out / 'CUY.pkl'
    if f.exists():
        with open(f, 'rb') as fh:
            CUY = pickle.load(fh)
    else:
        offs = np.cumsum([0] + [sizes[c] for c in cks])
        N = int(offs[-1])
        ubits = np.zeros(N, np.uint64)
        ybits = np.zeros(N, np.uint64)
        assert len(pieces) <= 64
        for col, cls, bits in ((0, 'u', ubits), (1, 'y', ybits)):
            kdir = out / f'k{cls}'
            kdir.mkdir(exist_ok=True)
            for i, c in enumerate(cks):
                A = sets.get(c)
                kk = ct._k1_of(np.ascontiguousarray(A[:, col]))
                b = (kk >> np.uint64(59)).astype(np.int64) % NB
                rows = np.arange(offs[i], offs[i + 1], dtype=np.uint64)
                for k in range(NB):
                    m = b == k
                    if m.any():
                        np.save(kdir / f'{k}_{i}.npy', np.stack([kk[m], rows[m]], axis=1))
                del A, kk, b, rows
            for k in range(NB):
                fs = sorted(kdir.glob(f'{k}_*.npy'))
                if not fs:
                    continue
                Q = np.concatenate([np.load(x) for x in fs])
                Q = Q[np.argsort(Q[:, 0], kind='stable')]
                q, rows = Q[:, 0].copy(), Q[:, 1].astype(np.int64)
                lo, hi = q[0], q[-1]
                for p in pieces:
                    arr = np.load(npy / f'{ct.piece_name(pattern, *p)}_{cls}.npy', mmap_mode='r')
                    a, b2 = np.searchsorted(arr, lo), np.searchsorted(arr, hi, side='right')
                    _mark32(q, rows, np.asarray(arr[a:b2]), bits, np.uint64(1) << np.uint64(pidx[p]))
                del Q, q, rows
            shutil.rmtree(kdir)
            log(f'membership {cls}')
        none = len(pieces)
        M = np.zeros((len(cks), none + 1, none + 1), np.int64)
        for i, c in enumerate(cks):
            A = sets.get(c)
            sl = slice(offs[i], offs[i + 1])
            yb = ybits[sl].copy()
            yb[A[:, 1] == 0] = 0
            _cuy_acc(M, i, ubits[sl], yb, A[:, 1] == 0, A[:, 0] == 1, none)
        del ubits, ybits
        CUY = {}
        for ci, c in enumerate(cks):
            for iu, iy in np.argwhere(M[ci]):
                pu = pieces[iu] if iu < none else None
                py = pieces[iy] if iy < none else None
                if pu is not None and py is not None and py[0] != (pu[0] + pu[1]) % P:
                    continue
                CUY[c, pu, py] = int(M[ci, iu, iy])
        with open(f, 'wb') as fh:
            pickle.dump(CUY, fh)
    log('context-combo overlaps')

    # 4. x | U for single layouts, set by set
    mkeys, mvals, maxx = ct._xmap(pieces, xex)
    f = out / 'BAD.pkl'
    if f.exists():
        with open(f, 'rb') as fh:
            BAD = pickle.load(fh)
    else:
        lo_in = {p: ct.inexact_lo(extra[p]) for p in pieces}
        hx_in = {p: extra[p]['hx'] - extra[p]['hx_ex'] for p in pieces}
        BAD = {}
        for c in cks:
            us = np.ascontiguousarray(sets.get(c)[:, 0])
            b = _bad_counts(us, mkeys, mvals, len(pieces), maxx) if len(us) else np.zeros(len(pieces), np.int64)
            Su, Uhi = ct.u_classes(us)
            for i, p in enumerate(pieces):
                BAD[p, c] = int(b[i]) + big._agg_bad(hx_in[p], lo_in[p], Su, Uhi)
        with open(f, 'wb') as fh:
            pickle.dump(BAD, fh)
    log('x | U for contexts')

    # 5. x | U inside pairs, bucket by bucket (saved after each bucket: the sum and the next bucket in one file,
    # replaced atomically, so a restart never adds a bucket twice)
    f = out / 'BP.npy'
    if f.exists():
        BP = np.load(f)
    else:
        part = out / 'BP_part.npz'
        if part.exists():
            z = np.load(part)
            BP, start = z['BP'], int(z['next'])
        else:
            BP = np.zeros((len(pieces), len(pieces), len(cks), len(cks)), np.int32)
            start = 0
        for k in range(start, NB):
            A, gid, _ = bucket(k)
            _badpair_acc(BP, gid, A[:, 1].copy(), A[:, 4].astype(np.int64), mkeys, mvals, maxx)
            del A, gid
            tmp = out / 'BP_part.tmp.npz'
            np.savez(tmp, BP=BP, next=k + 1)
            os.replace(tmp, part)
            log(f'  x | U pairs: bucket {k + 1}/{NB}')
        np.save(out / 'BP.tmp.npy', BP)
        os.replace(out / 'BP.tmp.npy', f)
        os.remove(part)
    log('x | U inside context pairs')

    T = dict(P=P, ML=ML, MC=MC, pieces=pieces, pidx=pidx, cnt=cnt, W=W, C=sizes,
             cks=cks, cidx=cidx, I=I, CC=CC, CUY=CUY, BAD=BAD, BP=BP, BPu=BPu)
    with open(out / 'tables.pkl', 'wb') as fh:
        pickle.dump(T, fh)
    log(f'saved {out / "tables.pkl"}')


if __name__ == '__main__':
    main()
