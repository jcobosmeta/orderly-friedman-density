#!/usr/bin/env bash
# A080035 base 10 on a Google Cloud VM (Ubuntu 24.04, 8 vCPUs, 128 GB, 250 GB disk):
# pieces up to 10 digits with their keys, contexts up to 8 digits, then the 11-digit pieces.
# Every step resumes where it stopped: after a Spot stop, start the VM and run this again.
# Then the tables (pieces up to 11 digits, contexts up to 8), the growth rates and the exact check.
# With PUSH_RESULTS=1, small results (counts, growth rates, logs) are pushed to the branch
# cloud/b10 of the clone's origin after each step (needs push rights); otherwise they stay in
# cloud/out/b10. The 8 Nov 2026 run (data/proof_b10_357/) was made by this script in the project's
# working repository, where the package was still called ptp.
#
# Once per VM (in the SSH window):
#   sudo apt-get update && sudo apt-get install -y git python3-venv tmux
#   git clone https://github.com/jcobosmeta/orderly-friedman-density && cd orderly-friedman-density/code
# Rerun after an update: git pull, then the line below.
# Run (tmux keeps it going when the browser window closes; reattach with: tmux attach -t b10):
#   tmux new -s b10 'bash cloud/gcp_b10.sh; bash'
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD
if [ ! -x ~/venv/bin/python ]; then
  python3 -m venv ~/venv
  ~/venv/bin/pip install -q -r requirements.txt
fi
PY=~/venv/bin/python
export PYTHONPATH=$ROOT
# parallel numba functions (classify, _bad_counts) are called from several threads at once: Linux's
# default threading layer (workqueue) aborts on that, OpenMP doesn't (it is what Windows uses)
export NUMBA_THREADING_LAYER=omp
dpkg -s libgomp1 > /dev/null 2>&1 || sudo apt-get install -y libgomp1
$PY - <<'EOF'
from concurrent.futures import ThreadPoolExecutor
import numba
from numba import njit, prange
@njit(parallel=True)
def f(n):
    s = 0
    for i in prange(n):
        s += i
    return s
with ThreadPoolExecutor(4) as ex:
    assert all(r == 4999950000 for r in ex.map(lambda _: f(100000), range(64)))
print('numba threading layer:', numba.threading_layer(), flush=True)
EOF
KEYDIR=$ROOT/data/checkpoints/orderly_big_keys/keys_b10_357
WORK=$ROOT/data/checkpoints/orderly_big_keys/pieces11
CTX=$ROOT/data/checkpoints/ctx357_m8
OUT=$ROOT/cloud/out/b10
mkdir -p "$KEYDIR" "$WORK" "$CTX" "$OUT"
exec > >(tee -a "$OUT/log.txt") 2>&1

# commit cloud/out/b10 to the branch cloud/b10 and push it, without touching this checkout's branch or index
push_out() {
  [ "${PUSH_RESULTS:-0}" = 1 ] || return 0
  local idx; idx=$(mktemp)
  GIT_INDEX_FILE=$idx git read-tree HEAD
  GIT_INDEX_FILE=$idx git add -f cloud/out/b10
  local tree; tree=$(GIT_INDEX_FILE=$idx git write-tree)
  rm -f "$idx"
  local c; c=$(GIT_AUTHOR_NAME=gcp-vm GIT_AUTHOR_EMAIL=gcp-vm@localhost GIT_COMMITTER_NAME=gcp-vm     GIT_COMMITTER_EMAIL=gcp-vm@localhost git commit-tree "$tree" -p HEAD -m "cloud/b10: $1")
  git push -q -f origin "$c:refs/heads/cloud/b10" && echo "pushed: $1"
}
echo "== start $(date -u +%FT%TZ): $(nproc) cpus, $(free -g | awk '/Mem/{print $2}') GB, $(df -h . | awk 'NR==2{print $4}') free"

# 1 + 2 at the same time: contexts up to 8 digits (one thread, ~30 min, ~10 GB), and
# pieces up to 10 digits with keys (~1 h on 8 threads), then one .npy per (piece, class)
if [ ! -f "$CTX/below_8.npz" ]; then
  $PY -m friedman.ctx_engine 10 357 8 "$CTX" stream > "$OUT/ctx_m8.log" 2>&1 &
  CTXPID=$!
fi
if [ ! -f "$KEYDIR/counts.json" ]; then
  $PY -m friedman.ctx_pieces 10 357 10 8 "$KEYDIR"
fi
$PY - "$KEYDIR" <<'EOF'
import sys, numpy as np
from pathlib import Path
kd = Path(sys.argv[1]); npy = kd / 'npy'; npy.mkdir(exist_ok=True)
for f in sorted(kd.glob('*.npz')):
    if not f.stem.isdigit():
        continue
    z = np.load(f)
    for c in ('x', 'u', 'y', 'za', 'zb'):
        g = npy / f'{f.stem}_{c}.npy'
        if not g.exists():
            np.save(npy / f'{f.stem}_{c}.tmp.npy', np.sort(z[c]))
            (npy / f'{f.stem}_{c}.tmp.npy').replace(g)
    f.unlink()  # the .npy files hold the same keys
print('keys split per class', flush=True)
EOF
if [ -n "${CTXPID:-}" ]; then wait "$CTXPID"; fi
tail -2 "$OUT/ctx_m8.log" || true

# 3. the 11-digit pieces: 4 threads, ~8 slices per piece (~20 GB each)
$PY -m friedman.ctx_pieces_big 10 357 11 4 "$KEYDIR" "$WORK" 1.115e8

# 4. the small results so far
cp "$KEYDIR/counts.json" "$OUT/counts_L10.json"
cp "$KEYDIR/counts_L11.json" "$OUT/"
push_out "pieces up to 11 digits"

# 5. tables with pieces up to 11 digits and contexts up to 8 (nothing reused: REUSE none; every step resumes)
TAB=$ROOT/data/checkpoints/tables_11_8
$PY -m friedman.ctx_tables_big "$KEYDIR" 357 11 8 "$CTX/below_8.npz" "$CTX" none "$TAB"
rm -rf "$TAB/buckets" "$TAB/buckets_exact"

# 6. growth rates in floats (layouts mu, pairs rho, distinct >= mu^2/rho; base 10 needs > 10)
if [ ! -s "$OUT/summary_11_8.txt" ]; then
  $PY - "$TAB/tables.pkl" > "$OUT/summary_11_8.tmp" <<'EOF'
import pickle, sys, time
from friedman import ctx_ops as co
T = pickle.load(open(sys.argv[1], 'rb'))
for u0, cls in ((True, None), (False, None), (False, (0,))):
    co.OPTS['u0'] = u0
    t = time.time()
    mu, rho, d = co.summary(T, cls)
    print(f'pieces 11, contexts 8, classes {cls or "all"}, U-only before nested y {u0}: '
          f'layouts mu {mu:.4f}, pairs rho {rho:.4f}, distinct >= {d:.4f}  [{time.time()-t:.0f}s]', flush=True)
EOF
  mv "$OUT/summary_11_8.tmp" "$OUT/summary_11_8.txt"
fi
cat "$OUT/summary_11_8.txt"
push_out "growth rates, pieces 11, contexts 8"

# 7. the exact check (proves the counting lemma if it passes)
if [ ! -s "$OUT/exact_11_8.txt" ]; then
  $PY -m friedman.ctx_exact "$TAB/tables.pkl" 10 > "$OUT/exact_11_8.tmp" 2>&1
  mv "$OUT/exact_11_8.tmp" "$OUT/exact_11_8.txt"
fi
tail -5 "$OUT/exact_11_8.txt"
push_out "exact check, pieces 11, contexts 8"
echo "== done $(date -u +%FT%TZ)"
