"""The base-10 tables in a file that is safe to download: `.npz`, read with `allow_pickle=False`.

The tables (`ctx_tables.py`, `ctx_tables_big.py`) are a dict of ints, tuples, nested dicts with
tuple keys, and numpy arrays, and those scripts save them with pickle. Loading a pickle can run
code, so the copy for others to download is this `.npz` instead: every array is stored as a
plain array, and everything else as one JSON string (tuples, dicts and None are tagged, so they
come back as tuples, dicts in their original order, and None; ints stay exact).

    python -m friedman.tables_io tables.pkl tables.npz   # convert, then check the round trip

`load_tables` reads either format; `ctx_exact.py` and `ctx_ops.py` use it. Only open a `.pkl`
that you made yourself.
"""

import json
import sys

import numpy as np


def _enc(v, arrays):
    if isinstance(v, np.ndarray):
        name = f'a{len(arrays)}'
        arrays[name] = v
        return {'a': name}
    if v is None or isinstance(v, (bool, str)):
        return v
    if isinstance(v, (int, np.integer)):
        return int(v)
    if isinstance(v, tuple):
        return {'t': [_enc(x, arrays) for x in v]}
    if isinstance(v, list):
        return {'l': [_enc(x, arrays) for x in v]}
    if isinstance(v, dict):
        return {'d': [[_enc(k, arrays), _enc(x, arrays)] for k, x in v.items()]}
    raise TypeError(f'cannot store {type(v).__name__}')


def _dec(v, arrays):
    if not isinstance(v, dict):
        return v
    (tag, x), = v.items()
    if tag == 'a':
        return arrays[x]
    if tag == 't':
        return tuple(_dec(y, arrays) for y in x)
    if tag == 'l':
        return [_dec(y, arrays) for y in x]
    if tag == 'd':
        return {_dec(k, arrays): _dec(y, arrays) for k, y in x}
    raise ValueError(f'unknown tag {tag!r}')


def save_tables(T, path):
    """Write `T` to `path` (.npz, compressed)."""
    arrays = {}
    meta = json.dumps(_enc(T, arrays), separators=(',', ':'))
    np.savez_compressed(path, __meta__=np.frombuffer(meta.encode('utf-8'), np.uint8), **arrays)


def load_tables(path):
    """Read tables saved by `save_tables` (.npz, no pickle) or by the table scripts (.pkl)."""
    path = str(path)
    if path.endswith('.npz'):
        with np.load(path, allow_pickle=False) as z:
            arrays = {k: z[k] for k in z.files if k != '__meta__'}
            meta = json.loads(z['__meta__'].tobytes().decode('utf-8'))
        return _dec(meta, arrays)
    import pickle  # only for tables you made yourself
    with open(path, 'rb') as fh:
        return pickle.load(fh)


def same(a, b):
    """Exact equality: types, values, dict order, array dtype and shape."""
    if type(a) is not type(b):
        return False
    if isinstance(a, np.ndarray):
        return a.dtype == b.dtype and a.shape == b.shape and np.array_equal(a, b)
    if isinstance(a, dict):
        return list(a) == list(b) and all(same(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


if __name__ == '__main__':
    src, dst = sys.argv[1], sys.argv[2]
    T = load_tables(src)
    save_tables(T, dst)
    ok = same(T, load_tables(dst))
    print(f'{src} -> {dst}: round trip {"exact" if ok else "DIFFERS"}')
    sys.exit(0 if ok else 1)
