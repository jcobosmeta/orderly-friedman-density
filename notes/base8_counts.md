# The base-8 counts, proved in Lean

`Base8Counts` (`OrderlyFriedman/Cert8.lean`) was the one hypothesis of the base-8 theorem. It is now
a theorem, `base8Counts` (`Cert8Counts.lean`), and
`orderlyFriedman_density_one_base8_unconditional` (`Proved8.lean`) has no hypotheses. This note says
what had to be shown, why it was feasible, and what it costs. Numbers marked *measured* come from a
4-core, 16 GB cloud machine on 22 December 2026; *computed* means by Python, not by Lean.

## What `Base8Counts` asserts

There is a `NestCert 8 [3,5,7]` with `B = 64`, `Bz = 64`, `zmin = 73` and at least the counts of
`Cert8/Tables.lean`. Per start phase `h` (3) and length `L` (1 to 7), the sets it needs are all
parts of one set, the positive integers that the piece makes and no shorter piece of the same phase
makes, below `2^64`:

| Length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | all |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| phase 0 | 1 | 5 | 28 | 187 | 1,240 | 8,041 | 57,813 | 67,315 |
| phase 1 | 1 | 5 | 32 | 183 | 1,186 | 8,914 | 57,120 | 67,441 |
| phase 2 | 1 | 5 | 33 | 175 | 1,266 | 8,668 | 52,964 | 63,112 |

- `y`: these values with both signs; `u`: those `≥ 2`; `z`: those `≥ 73`; `x`: those that are not
  perfect powers (183,283 of them). So **197,868 witnesses** are enough for `x`, `u`, `y` and `z`.
  All of them are needed: `ty8` is exactly twice these counts.
- The pairs `(x, U)` with `x ∤ U`: `tw8` adds up to **30.7 billion**. They can't be listed, so they
  need a counting argument.

Base 6 has 25,250 witnesses and base 7 has 40,159, so base 8 has 4.9 times base 7's. Bases 6 and 7
use only pairs with `u < x`, where `x ∤ u` is clear. That gives too few pairs here: `tw8` is made
with the tag rule (per `x`, the better of "`u < x`" and "`t ∤ u`" for a prime power `t` dividing `x`).

## Counting the pairs

The certificate takes *every* pair with `x ∤ U`, and Lean bounds the others. Each `x` gets a tag
`t ∣ x` (37 tags, from 1 to 59). Values are cut into buckets, four per power of 2. If `x ∣ u`, then
`t ∣ u`, and `u`'s bucket is not below `x`'s. So the pairs with `x ∣ u` are at most

    Σ over tags t and buckets b:  #{x in b with tag t} · #{u in b or above with t ∣ u}

This uses both halves of the tag rule at once, so few tags are enough. *Computed*, then checked by
the kernel (`tw8_le`): it reaches all 504 entries of `tw8`, some with nothing to spare. So the
tables did not have to change, and neither did the checks of the levels and the growth that rest on
them. No smaller set of witnesses was tried, since the full set fits.

## The data and the checks

A witness is 148 bits: value, length, tag, and the expression as a postfix program (4 bits per
symbol; the digits follow from the position). There are 1,071 chunks of at most 300 witnesses, each
of one phase and one bucket, in 39 modules (`Pack8/W*.lean`, 11 MB of source with the tag counts).
Per chunk the kernel checks every program, the order of the values, that each `x` is divisible by
its tag and is not a perfect power, and the counts by tag. `Cert8Counts.lean` then adds up the
products by tag for all phases and lengths at once, in one packed number, and compares with the
tables.

| Step | Time | Memory |
|:--|--:|--:|
| one base-7 module, 2,478 witnesses (`Cert7/W1a`), for comparison (*measured*) | 36 s | 3.4 GB |
| one base-8 module, 5,000 witnesses with tag counts (*measured*, two samples) | 53 s and 95 s | 3.5 GB |
| all 39 modules, two at a time (*measured*) | 54 min in all, about 27 min of waiting | about 3.5 GB each |
| the totals and the comparison with the tables (`Cert8Counts.lean`, *measured*) | 19 s | 4.3 GB |
| the rest of base 8 (`Cert8`, 40 check modules, one at a time, *measured*) | 12 min | |
| the generator, `python scripts/export_pack8.py --write` (*measured*) | 9 s | |

## What is trusted

Nothing new: no `sorry`, no `native_decide`, no axioms beyond Lean's three. The script only
proposes. Its value sets have the sizes that `code/friedman/orderly_check.py` gave for the tables,
in every phase and length (*computed*), but the proof does not rely on that.

Base 9 does not follow in the same way: its values have up to 4096 bits and its pieces up to 10
digits. That was not looked at here.
