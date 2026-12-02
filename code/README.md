# The computations

The Python behind the density proof: the value sets of digit strings, the certificates for bases
5 to 9, the base-10 pipeline (contexts, tables, the exact check), an independent second
implementation, and their tests. The Lean proof takes the counts for bases 8, 9 and 10 as
hypotheses (`Base8Counts`, `Base9Counts`, `Base10Counts`); this is the code that produces them.

These files are copies from the project's working repository (parker-power-towers, commit
`d2792f4`, 2 December 2026), with the same paths, so that every command in the paper runs here
unchanged. The working notes come with them: [density.md](sequences/A080035/density.md) (the
argument and every run), [operators.md](sequences/A080035/operators.md) (the base-10 family and
its operators), [review_b10.md](sequences/A080035/review_b10.md) and
[referee_report_1.md](sequences/A080035/referee_report_1.md) (the reviews and what was fixed),
[literature.md](sequences/A080035/literature.md). Some of their links point to files of the
working repository that are not copied here.

## Running it

Python 3.12 with numpy, mpmath and numba (`pip install -r requirements.txt`). Run everything from
this folder (`code/`). Checkpoints and caches go to `code/data/` (not tracked).

```
python -m unittest -v                                # the tests
python -m ptp.orderly_base --cert 5 234              # bases 5 to 8: Brand's lemma, exact
python -m ptp.orderly_base --cert 6 345
python -m ptp.orderly_base --cert 7 3456
python -m ptp.orderly_base --cert 8 357 --max-len 7
python -m ptp.orderly_check 8 357 7 --nested         # base 8 again, independent implementation (4 min)
python -m ptp.orderly_big --recheck sequences/A080035/certificate_b9_357.json   # base 9: the exact step
python -m ptp.ctx_exact tables.pkl 10                # base 10: the exact check (5 min, needs tables.pkl)
bash cloud/gcp_b10.sh                                # base 10 from scratch (~15 h, 8 vCPUs, 128 GB)
```

## Which file does what

| File | What |
|:--|:--|
| `ptp/orderly.py` | A080035's rules: the exact value set of every digit string |
| `ptp/orderly_base.py` | the same in any base; certificates for bases 5 to 8 (Brand's counting lemma; the nested encoding decodes `x^E·u + y` by Matveev's bound) |
| `ptp/orderly_engine.py` | the value sets compiled (numba, 64-bit) |
| `ptp/orderly_big.py` | value sets past 64 bits (to 4096) by fingerprints; base 9 (`certificate_b9_357.json`) |
| `ptp/orderly_check.py` | a second implementation, independent of the others (plain Python, exact fractions); the base-8 counts of `Base8Counts` |
| `ptp/ctx_engine.py`, `ctx_pieces.py`, `ctx_pieces_big.py`, `ctx_tables.py`, `ctx_tables_big.py` | base 10: contexts, pieces with their value keys, the intersection tables |
| `ptp/ctx_ops.py`, `ctx_exact.py` | base 10: the generating functions, the floating-point rates and the exact check (the counts of `Base10Counts`) |
| `ptp/ctx_bruteforce.py`, `ctx_hash_audit.py` | checks: the operators against brute force on small tables; the context grouping |
| `ptp/orderly_fast.py`, `ptp/tower.py` | helpers that the modules above import |
| `cloud/gcp_b10.sh` | the base-10 run on a cloud VM |
| `sequences/A080035/` | the base-9 certificates, the base-10 contexts and results (`proof_b10_357/`), and the notes |

The base-10 tables (`tables.pkl`, 750 MB; 36 MB gzipped) and the larger intermediate files are not
in the repository.
