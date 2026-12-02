"""Audit of the context hash in a finished ctx_tables_big run (referee report of 8 Nov 2026, finding 1).

Before 9 Nov 2026, ctx_tables_big grouped contexts by a 64-bit hash of (U, |Y|, sign) alone, for the context
intersections CC and the x | U pairs BP. That is exact only if no two different contexts share a hash. This
script checks that on the run's own context sets, and rebuilds CC with exact grouping to compare with the
tables file:

  - every pair of distinct contexts with the same hash (none means the old grouping was exact);
  - CC rebuilt exactly (ctx_tables_big.exact_groups) against tables.pkl's CC, entry by entry;
  - the set sizes against tables.pkl's C (ties these context files to the ones the run used);
  - SHA-256 of every input.

Usage: python -m friedman.ctx_hash_audit CTX_BELOW.npz CTX_LAST_DIR MC TABLES.pkl OUT.json
(one pass over the contexts per hash bucket: ~10 min and ~3 GB for 8-digit contexts)."""
import hashlib
import json
from .tables_io import load_tables
import sys
import time
from pathlib import Path

import numpy as np

from . import ctx_tables as ct
from .ctx_tables_big import NB, Sets, _hash3, exact_groups


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 24), b''):
            h.update(b)
    return h.hexdigest()


def main():
    below, lastdir, MC, tables, out = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4]), Path(sys.argv[5])
    t0 = time.time()
    T = load_tables(tables)
    sets = Sets(below, lastdir, MC)
    cks = sets.keys
    rep = {'tables': str(tables), 'below': str(below), 'lastdir': str(lastdir), 'MC': MC}
    rep['same_set_keys'] = list(cks) == list(T['cks'])
    sizes = {c: sets.size(c) for c in cks}
    rep['same_set_sizes'] = rep['same_set_keys'] and all(sizes[c] == T['C'][c] for c in cks)
    rep['records'] = int(sum(sizes.values()))
    print(f'{len(cks)} sets, {rep["records"]:,} records; keys match {rep["same_set_keys"]}, '
          f'sizes match {rep["same_set_sizes"]} [{time.time()-t0:.0f}s]', flush=True)
    CC = np.zeros((len(cks), len(cks)), np.int64)
    shared, distinct, examples = 0, 0, []
    for k in range(NB):
        parts = []
        for i, c in enumerate(cks):
            A = sets.get(c)
            h = _hash3(A)
            m = (h >> np.uint64(60)).astype(np.int64) % NB == k
            if m.any():
                parts.append(np.column_stack([h[m], A[m], np.full(int(m.sum()), i, np.uint64)]))
            del A, h, m
        A = np.concatenate(parts) if parts else np.zeros((0, 5), np.uint64)
        del parts
        A, gid, sh = exact_groups(A)
        ct._cooc_acc(CC, gid, A[:, 4].astype(np.int64))
        if sh:
            new = np.ones(len(A), bool)
            new[1:] = (A[1:, :4] != A[:-1, :4]).any(axis=1)
            idx = np.flatnonzero(new[1:] & (A[1:, 0] == A[:-1, 0])) + 1
            for j in idx[:20 - len(examples)]:
                examples.append({'hash': int(A[j, 0]), 'a': A[j - 1, 1:4].tolist(), 'b': A[j, 1:4].tolist()})
        shared += sh
        distinct += int(gid[-1]) + 1 if len(gid) else 0
        print(f'  bucket {k + 1}/{NB}: {len(A):,} records, {sh} distinct contexts sharing a hash '
              f'[{time.time()-t0:.0f}s]', flush=True)
        del A, gid
    rep['distinct_contexts'] = distinct
    rep['distinct_contexts_sharing_a_hash'] = shared
    rep['collision_examples'] = examples
    rep['hash_one_to_one'] = shared == 0
    rep['CC_exact_equals_tables'] = bool(np.array_equal(CC, T['CC']))
    rep['CC_max_abs_diff'] = int(np.abs(CC - T['CC']).max())
    rep['CC_diagonal_equals_set_sizes'] = bool(all(CC[i, i] == sizes[c] for i, c in enumerate(cks)))
    print(f'CC rebuilt exactly equals the tables\' CC: {rep["CC_exact_equals_tables"]} '
          f'(max difference {rep["CC_max_abs_diff"]}) [{time.time()-t0:.0f}s]', flush=True)
    rep['sha256'] = {str(tables.name): sha256(tables), str(below.name): sha256(below)}
    for f in sorted(lastdir.glob(f'*_{MC}.npy')):
        rep['sha256'][f.name] = sha256(f)
    rep['seconds'] = round(time.time() - t0)
    Path(out).write_text(json.dumps(rep, indent=1) + '\n')
    ok = rep['hash_one_to_one'] and rep['CC_exact_equals_tables'] and rep['same_set_sizes']
    print('AUDIT PASSED: the hash grouping was exact on this run' if ok else 'AUDIT FAILED', flush=True)


if __name__ == '__main__':
    main()
