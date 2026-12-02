"""piece_data (base, pattern, cap 4096) that also writes the K1 keys of each class (x, u, y, z1a, z1b)
of every piece to KEYDIR/<digits>.npz, for intersections between pieces (pair counts).
Checkpoints in data/checkpoints/orderly_big_keys/ (a piece checkpointed without its keys file is redone)."""
import os
import sys
import time
from pathlib import Path
import numpy as np
from . import orderly_big as big
from . import orderly_engine as oe

CAP = 4096
# set by main(): the keys directory, the wrapped functions and the current piece's key parts
state = {'name': None, 'parts': [], 'keydir': None, 'orig': None, 'orig_piece': None}


def flush():
    if state['name'] and state['parts']:
        out = {}
        for k in state['parts'][0]:
            out[k] = np.sort(np.concatenate([p[k] for p in state['parts']]))
        tmp = state['keydir'] / (state['name'] + '.tmp.npz')
        np.savez(tmp, **out)
        os.replace(tmp, state['keydir'] / (state['name'] + '.npz'))
    state['parts'] = []


def piece_hook(pattern, h, L):
    flush()
    dig = state['orig_piece'](pattern, h, L)
    state['name'] = ''.join(map(str, dig))
    return dig


def compact_keys(R, F, FL, isx, isu, isy, zok, vex, vlo, Bz=None, T1b=None, Z1a=None):
    Bz = state['Bz'] if Bz is None else Bz
    T1b = state['T1b'] if T1b is None else T1b
    Z1a = state['Z1a'] if Z1a is None else Z1a
    c = state['orig'](R, F, FL, isx, isu, isy, zok, vex, vlo, Bz=Bz, T1b=T1b, Z1a=Z1a)
    ex = (FL & big.F_EX) != 0
    hn, lo = F[:, big.HN], F[:, big.LO]
    z1a = zok & ((ex & (R[:, big.EN] < np.uint64(1 << Z1a))) | (~ex & (hn < np.float32(Z1a))))
    z1b = isy & (lo >= np.float32(T1b)) & (hn <= np.float32(Bz))
    k = R[:, big.K1]
    state['parts'].append({'x': k[isx].copy(), 'u': k[isu].copy(), 'y': k[isy].copy(),
                           'za': k[z1a].copy(), 'zb': k[z1b].copy()})
    return c


def main(argv=None):
    """python -m friedman.ctx_pieces BASE PATTERN MAX_LEN JOBS KEYDIR"""
    import json
    argv = sys.argv[1:] if argv is None else argv
    base = int(argv[0])
    pat = tuple(int(c) for c in argv[1])
    ML = int(argv[2])
    jobs = int(argv[3])
    KEYDIR = Path(argv[4])
    KEYDIR.mkdir(parents=True, exist_ok=True)
    cap = CAP
    big.CHECKPOINTS = big.CHECKPOINTS.parent / ('orderly_big_keys' + ('' if KEYDIR.name == 'keys_b10_357' else '_' + KEYDIR.name))
    tag = f"v6_b{base}_c{cap}_x{cap}_u{cap}_y{cap}"
    cdir = big.CHECKPOINTS / tag
    # a checkpoint without its keys file must be recomputed
    if cdir.exists():
        for f in cdir.glob('*.npz'):
            if not (KEYDIR / f.name).exists():
                print('removing checkpoint without keys:', f.name)
                f.unlink()
    state.update(keydir=KEYDIR, orig=big._compact, orig_piece=oe.piece, T1b=big.matveev_bits(cap, cap, cap),
                 Z1a=big.z1a_bits(cap, cap, cap), Bz=big.z_height(cap, cap))
    oe.piece = piece_hook
    big._compact = compact_keys
    t = time.time()
    sets = big.BigSets(base, cap)
    D = big.piece_data(sets, pat, ML, cap, cap, cap, verbose=True, jobs=jobs)
    flush()
    print(f'pieces done in {time.time() - t:.0f}s', flush=True)
    W = big.xu_pairs(D)
    S = {'x': {f'{h},{L}': d['nx'] for (h, L), d in D.items()}, 'u': {f'{h},{L}': d['nu'] for (h, L), d in D.items()},
         'y': {f'{h},{L}': d['y'] for (h, L), d in D.items()}, 'zbig': {f'{h},{L}': d['z1a'] for (h, L), d in D.items()},
         'zslot': {f'{h},{L}': d['z1b'] for (h, L), d in D.items()},
         'W': {f'{a[0]},{a[1]};{b[0]},{b[1]}': int(w) for (a, b), w in W.items()}}
    (KEYDIR / 'counts.json').write_text(json.dumps(S))
    np.savez(KEYDIR / 'x_exact.npz', **{f'{h}_{L}': d['x_exact'] for (h, L), d in D.items()})
    np.savez(KEYDIR / 'u_exact.npz', **{f'{h}_{L}': d['u_exact'] for (h, L), d in D.items()})
    print('saved', flush=True)


if __name__ == '__main__':
    main()
