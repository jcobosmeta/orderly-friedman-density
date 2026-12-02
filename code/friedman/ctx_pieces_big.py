"""Pieces of one long length (11 digits and up) for the context tables, out of core.

Like friedman/ctx_pieces.py (piece_data with the K1 keys of each class), but only for pieces of length L,
whose shorter pieces are already checkpointed (orderly_big_keys/v6_...). Each piece is built in
key-space slices (orderly_big.ints_streamed); every slice is saved to WORKDIR as it finishes (its
summary, and its keys per class cut into key-range buckets), so a restart loses one slice at most.
When a piece's slices are done, the buckets are sorted into KEYDIR/npy/<piece>_<class>.npy and the
summaries merged into the piece's checkpoint (without its integer keys, which only a longer piece
would need: the file has keys_omitted = 1), and the slice files deleted.

Usage: python -m friedman.ctx_pieces_big BASE PATTERN L JOBS KEYDIR WORKDIR [PART_SIZE]
  e.g. python -m friedman.ctx_pieces_big 10 357 11 2 KEYDIR D:/.../pieces11
Writes KEYDIR/counts_L<L>.json (x, u, y, z1a, z1b counts of each new piece)."""
import json
import math
import os
import shutil
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from numpy.lib.format import open_memmap

from . import orderly_big as big
from .orderly_engine import piece

CAP = 4096
CLASSES = ('x', 'u', 'y', 'za', 'zb')
NB = 16  # key-range buckets (K1 < P1 < 2^63: top 4 bits of 63)
SHIFT = np.uint64(59)


def ckpt_dir(base):
    return big.CHECKPOINTS.parent / 'orderly_big_keys' / f'v6_b{base}_c{CAP}_x{CAP}_u{CAP}_y{CAP}'


class Ctx:
    def __init__(self, base):
        self.sets = big.BigSets(base, CAP)
        self.pk = big.power_keys(min(CAP, big.BLIST))
        self.pT = big._key_table(self.pk)
        self.zmin, self.Bz = big.z_min(CAP), big.z_height(CAP, CAP)
        self.T1b, self.Z1a = big.matveev_bits(CAP, CAP, CAP), big.z1a_bits(CAP, CAP, CAP)


def class_keys(R, F, FL, cls, cx):
    """The K1 keys of each class, as friedman/ctx_pieces.compact_keys takes them."""
    isx, isu, isy, zok = cls[0], cls[1], cls[2], cls[3]
    ex = (FL & big.F_EX) != 0
    hn, lo = F[:, big.HN], F[:, big.LO]
    z1a = zok & ((ex & (R[:, big.EN] < np.uint64(1 << cx.Z1a))) | (~ex & (hn < np.float32(cx.Z1a))))
    z1b = isy & (lo >= np.float32(cx.T1b)) & (hn <= np.float32(cx.Bz))
    k = R[:, big.K1]
    return {'x': k[isx], 'u': k[isu], 'y': k[isy], 'za': k[z1a], 'zb': k[z1b]}


def do_slice(cx, dig, full_len, q, nparts, expect, seen, seenT, sdir):
    s = big.ints_streamed(cx.sets, dig, full_len, 1 << 22, q, nparts, expect)
    nvals = len(s)
    new = big._new_mask(s.R, s.FL, seen, seenT)
    R, F, FL = s.R[new], s.F[new], s.FL[new]
    del s
    cls = big.classify(R, F, FL, CAP, CAP, CAP, cx.pk, cx.pT, min(CAP, big.BLIST), cx.zmin, cx.Bz)
    c = big._compact(R, F, FL, *cls, Bz=cx.Bz, T1b=cx.T1b, Z1a=cx.Z1a)
    keys = class_keys(R, F, FL, cls, cx)
    del R, F, FL, cls
    for name, k in keys.items():
        k = np.sort(k)
        cut = np.searchsorted(k >> SHIFT, np.arange(NB + 1, dtype=np.uint64))
        for b in range(NB):
            np.save(sdir / f'{q}_{name}_{b}.npy', k[cut[b]:cut[b + 1]])
    c['nvals'] = nvals
    tmp = sdir / f'{q}_c.tmp.npz'
    np.savez(tmp, **c)
    os.replace(tmp, sdir / f'{q}_c.npz')  # written last: the slice's done marker
    return q, c['nx']


def merge_summaries(sdir, nparts):
    """Sum the counts and histograms, concatenate and sort the arrays (once)."""
    acc, arrs = {}, {}
    for q in range(nparts):
        z = np.load(sdir / f'{q}_c.npz')
        for k in z.files:
            v = z[k]
            if v.ndim == 0:
                acc[k] = acc.get(k, 0) + v.item()
            elif k.startswith('h'):
                acc[k] = acc[k] + v if k in acc else v.copy()
            else:
                arrs.setdefault(k, []).append(v)
    for k, parts in arrs.items():
        acc[k] = np.sort(np.concatenate(parts))
        del parts[:]
    return acc


def merge_keys(sdir, nparts, out_dir, name):
    for cls in CLASSES:
        f = out_dir / f'{name}_{cls}.npy'
        if f.exists():
            continue
        sizes = [[int(np.load(sdir / f'{q}_{cls}_{b}.npy', mmap_mode='r').shape[0]) for b in range(NB)]
                 for q in range(nparts)]
        n = sum(map(sum, sizes))
        tmp = out_dir / f'{name}_{cls}.tmp.npy'
        out = open_memmap(tmp, mode='w+', dtype=np.uint64, shape=(n,))
        at = 0
        for b in range(NB):
            A = np.concatenate([np.load(sdir / f'{q}_{cls}_{b}.npy') for q in range(nparts)])
            A.sort()
            out[at:at + len(A)] = A
            at += len(A)
            del A
        out.flush()
        del out
        os.replace(tmp, f)


def run_piece(cx, base, pat, h, L, jobs, keydir, work, part_size, full_len=8, out_ckpt=None):
    dig = piece(pat, h, L)
    name = ''.join(map(str, dig))
    cdir = ckpt_dir(base)
    npy = keydir / 'npy'
    npy.mkdir(parents=True, exist_ok=True)
    out_ckpt = cdir if out_ckpt is None else out_ckpt
    done_f = out_ckpt / f'{name}.npz'
    if done_f.exists() and all((npy / f'{name}_{c}.npy').exists() for c in CLASSES):
        z = np.load(done_f)
        print(f'  {name}: done before', flush=True)
        return {k: z[k].item() for k in ('nx', 'nu', 'y', 'z1a', 'z1b')}
    t0 = time.time()
    sdir = work / name
    sdir.mkdir(parents=True, exist_ok=True)
    # the integers of shorter pieces from this start (to keep only new ones), and the slice plan
    seen = []
    for l in range(1, L):
        f = cdir / (''.join(map(str, piece(pat, h, l))) + '.npz')
        if f.exists():
            seen.append(np.load(f)['keys'])
        else:  # short pieces have no checkpoint (orderly_big saves L >= 6)
            s = cx.sets.get(piece(pat, h, l))
            seen.append(s.R[(s.FL & big.F_INT) != 0][:, :2].copy())
    nint_prev = len(seen[-1])
    seen = np.concatenate(seen)
    seenT = big._key_table(seen)
    plan_f = sdir / 'plan.json'
    if plan_f.exists():
        plan = json.loads(plan_f.read_text())
    else:
        nparts = max(1, math.ceil(10 * nint_prev / part_size))
        plan = {'nparts': nparts, 'expect': int(12 * nint_prev / nparts) + 1024, 'full_len': full_len}
        plan_f.write_text(json.dumps(plan))
    nparts, expect, full_len = plan['nparts'], plan['expect'], plan['full_len']
    todo = [q for q in range(nparts) if not (sdir / f'{q}_c.npz').exists()]
    print(f'  {name}: {nparts} slices, {nparts - len(todo)} done before; {len(seen):,} shorter integers  '
          f'[{time.time() - t0:.0f}s]', flush=True)
    if todo:
        # the full sets of every substring up to full_len digits, and their inverses, before threads share them
        for i in range(L):
            for j in range(i + 1, min(L, i + full_len) + 1):
                if (i, j) != (0, L):
                    cx.sets.get(dig[i:j]).inv()
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = [ex.submit(do_slice, cx, dig, full_len, q, nparts, expect, seen, seenT, sdir) for q in todo]
            for k, fu in enumerate(futs):
                q, nx = fu.result()
                print(f'    {name} slice {q + 1}/{nparts}: x {nx:,}  ({k + 1}/{len(todo)} this run) '
                      f'[{time.time() - t0:.0f}s]', flush=True)
    del seen, seenT
    merge_keys(sdir, nparts, npy, name)
    print(f'  {name}: keys sorted [{time.time() - t0:.0f}s]', flush=True)
    c = merge_summaries(sdir, nparts)
    nvals = c.pop('nvals')
    tmp = out_ckpt / f'{name}.tmp.npz'
    np.savez(tmp, keys=np.zeros((0, 2), np.uint64), keys_omitted=1, nints=nvals, **c)
    os.replace(tmp, done_f)
    shutil.rmtree(sdir)  # the slices are merged: free the disk
    print(f'  {name}: {nvals:,} integers: x {c["nx"]:,}, u {c["nu"]:,}  [{time.time() - t0:.0f}s]', flush=True)
    return {k: c[k] for k in ('nx', 'nu', 'y', 'z1a', 'z1b')}


def main():
    base, pat, L, jobs = int(sys.argv[1]), tuple(int(c) for c in sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    keydir, work = Path(sys.argv[5]), Path(sys.argv[6])
    part_size = int(float(sys.argv[7])) if len(sys.argv) > 7 else 24_000_000
    cx = Ctx(base)
    t = time.time()
    counts = {}
    for h in range(len(pat)):
        counts[f'{h},{L}'] = run_piece(cx, base, pat, h, L, jobs, keydir, work, part_size)
    (keydir / f'counts_L{L}.json').write_text(json.dumps(counts))
    print(f'done in {time.time() - t:.0f}s', flush=True)


if __name__ == '__main__':
    main()
