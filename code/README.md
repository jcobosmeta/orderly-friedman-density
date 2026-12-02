# The computations

The Python behind the density proof: the value sets of digit strings, the certificates for bases
5 to 9, the base-10 pipeline (contexts, tables, the exact check), an independent second
implementation, and their tests. The Lean proof takes the counts for bases 8, 9 and 10 as
hypotheses (`Base8Counts`, `Base9Counts`, `Base10Counts`); this is the code that produces them.
What each run gave, and why, is in [`../notes/density.md`](../notes/density.md).

## Running it

Python 3.12 with numpy, mpmath and numba (`pip install -r requirements.txt`). Run everything from
this folder. Checkpoints and caches go to `data/checkpoints/` and `data/cache/` (not tracked).

```
python -m unittest -v                                    # the tests
python -m friedman.orderly_base --cert 5 234             # bases 5 to 8: Brand's lemma, exact
python -m friedman.orderly_base --cert 6 345
python -m friedman.orderly_base --cert 7 3456
python -m friedman.orderly_base --cert 8 357 --max-len 7
python -m friedman.orderly_check 8 357 7 --nested        # base 8 again, independently (4 min)
python -m friedman.orderly_big --recheck data/certificate_b9_357.json   # base 9: the exact step
python -m friedman.ctx_exact data/proof_b10_357/tables.npz 10   # base 10: the exact check (13 min)
bash cloud/gcp_b10.sh                                    # base 10 from scratch (~15 h, 128 GB)
```

The base-10 exact check reads the tables of the 8 November run, `data/proof_b10_357/tables.npz` (36 MB, SHA-256
`c10dd42a4cdfc9287245c2b8431b8b7aff9905a20091859f7e9a7ad5106888c2`). The run saved them as `tables.pkl` (750 MB, its SHA-256 is in
`data/proof_b10_357/hash_audit_11_8.json`); `python -m friedman.tables_io tables.pkl tables.npz`
made the `.npz` and checked that it reads back identical. The exact check run on it (2 December 2026,
`data/proof_b10_357/exact_11_8_npz.txt`) prints the same lines as the original run. A pickle can run code when it is loaded,
so only the `.npz` is published; `friedman/tables_io.py` reads it with `allow_pickle=False`.

## Which file does what

| File | What |
|:--|:--|
| `friedman/orderly.py` | A080035's rules: the exact value set of every digit string |
| `friedman/orderly_base.py` | the same in any base; certificates for bases 5 to 8 (Brand's counting lemma; the nested encoding decodes `x^E·u + y` by Matveev's bound) |
| `friedman/orderly_engine.py` | the value sets compiled (numba, 64-bit) |
| `friedman/orderly_big.py` | value sets past 64 bits (to 4096) by fingerprints; base 9 |
| `friedman/orderly_check.py` | a second implementation, independent of the others (plain Python, exact fractions); the base-8 counts of `Base8Counts` |
| `friedman/ctx_engine.py`, `ctx_pieces.py`, `ctx_pieces_big.py`, `ctx_tables.py`, `ctx_tables_big.py` | base 10: contexts, pieces with their value keys, the intersection tables |
| `friedman/ctx_ops.py`, `ctx_exact.py` | base 10: the generating functions, the floating-point rates and the exact check (the counts of `Base10Counts`) |
| `friedman/tables_io.py` | the tables in a format safe to download (`.npz`, no pickle) |
| `friedman/ctx_bruteforce.py`, `ctx_hash_audit.py` | checks: the operators against brute force on small tables; the context grouping |
| `friedman/tower.py`, `friedman/orderly_fast.py` | helpers (integer roots; the search for the sequence's terms, used by the suffix search in `orderly_base`) |
| `cloud/gcp_b10.sh` | the base-10 run on a cloud VM |
| `data/certificate_b9_357*.json` | the base-9 certificates (`certificate_b9_357.json` is the one `Base9Counts` takes its counts from) |
| `data/contexts_b10_357.json` | base-10 context counts and float estimates |
| `data/proof_b10_357/` | the base-10 run: its tables (`tables.npz`), its log, the counts, the exact check's output (on the original tables and on `tables.npz`), the hash audit |

## History

The code was written in the project's working repository and copied here on 2 December 2026, with
the package renamed from `ptp` to `friedman` and the data moved to `data/`. The records in
`data/` keep the names of that time (`ptp.ctx_exact`, `sequences/A080035/...`).
