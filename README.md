# orderly-friedman-density

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25089648.svg)](https://doi.org/10.5281/zenodo.25089648)

The orderly Friedman numbers (OEIS [A080035](https://oeis.org/A080035)'s rules) have natural
density 1 in bases 5 to 10. This repository holds the proof in Lean 4 (with Mathlib), the
computations it relies on, and the paper, *Orderly Friedman numbers have density 1 in bases 5 to
10*. The paper cites a tagged release, so the version it relies on stays fixed.

| Folder | What |
|:--|:--|
| [`OrderlyFriedman/`](OrderlyFriedman/) | the Lean proof (this README) |
| [`code/`](code/) | the Python computations behind the counts that the Lean proof takes as hypotheses, with their data and working notes |
| [`paper/`](paper/) | the paper (a reading draft for now) |

## Results

- **Orderly Friedman numbers (OEIS A080035's rules) have natural density 1 in base 5**
  (`OrderlyFriedman.orderlyFriedman_density_one_base5`), proved with no `sorry` and no
  `native_decide`. This is the pilot for the paper's base-10 proof. It uses the same
  definitions and the same three steps (infix, positions, counting), and it needs neither
  Matveev's theorem nor heavy computation.
- **The same in bases 6 and 7**
  (`OrderlyFriedman.orderlyFriedman_density_one_base6_proved`, `…_base7_proved`), with no hypotheses.
  They use Matveev's lower bound for linear forms in logarithms (rational case), stated here as
  `MatveevRational` (`Matveev.lean`) and proved in `MatveevProof.lean` from the Lean proof of
  Matveev's theorem in [lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem),
  a dependency of this project. Everything else, including the 65,409 witnesses of the two
  certificates, is checked by the kernel.
- **Base 8** (`OrderlyFriedman.orderlyFriedman_density_one_base8_unconditional`), with no
  hypotheses. The first base through the nested slot encoding. The counts are the proposition
  `Base8Counts`: the pieces of `357…` make at least the computed numbers of suitable values (from
  `code/friedman/orderly_check.py`, pairs by a tag rule). It is proved in `Cert8Counts.lean`, from
  197,868 packed witnesses ([how](notes/base8_counts.md)); the theorem that takes it as a
  hypothesis is kept (`…_base8_proved`). The rest is checked by the kernel: the table of level counts, the growth step at rate
  `1601/200 > 8`, the window, and everything from there to density 1. This is the shape planned
  for bases 9 and 10.
- **Base 9, given the counts** (`OrderlyFriedman.orderlyFriedman_density_one_base9_proved`).
  The same shape with 4096-bit values: the hypothesis `Base9Counts` takes its counts from
  `code/data/certificate_b9_357.json` (10-digit pieces, no slots at level 1, values by
  fingerprints in `code/friedman/orderly_big.py`). Nested `y` must reach 72 digits (at rate 9 the long ones
  carry much of the growth); the kernel checks the level table, the growth step at
  `9001/1000 > 9`, the window, and everything from there to density 1.
- **Base 10, given the counts** (`OrderlyFriedman.orderlyFriedman_density_one_base10_proved`). The paper's base-10 proof (contexts, a second
  moment, an exact check on 750 MB of tables) gives layout counts above `10.1353^n` for
  infinitely many `n` and at most `C · 3.2047^(2n)` pairs of layouts with equal chains. The
  layouts are defined in Lean (`Ctx10.lean`: the five kinds of level, contexts, combos, nested
  `y`), and Lean proves that each one is made by its digits (`Ctx.val_makes`), the level bounds
  (`Ctx.val_bounds`), and the decoding that turns equal values into equal chains (`Ctx.decode`,
  from `MatveevRational`). The two counts, with a little room, are the hypothesis
  `Base10Counts`; from them Lean proves the second moment (distinct values
  `≥ layouts² / pairs`), the padding of runs to whole copies, and density 1 from counts along a
  subsequence of lengths.

## Checking it

```
lake exe cache get    # precompiled Mathlib (once)
lake build            # checks every proof; prints what the main theorem rests on
```

The build prints the axioms behind the three main theorems and each step: only Lean's three
standard axioms, `propext`, `Classical.choice` and `Quot.sound` (bases 9 and 10 take their counts
as hypotheses of the statement, not axioms). The theorems without `_proved` in their names are
the same results with `MatveevRational` as a hypothesis; `_proved` plugs in `matveevRational`. Every computation runs in Lean's kernel
(`decide +kernel`), so the compiler isn't trusted either.

Most of the build is the kernel checking certificates: base 5 about 3.5 minutes; bases 6 and 7
about 25 minutes more on 8 cores; base 8 about 30 minutes more (40 small check modules, one at a
time), and its witnesses about 55 minutes
(39 modules of about 3.5 GB, half that two at a time); base 9 about 2 hours more (177 small check modules, one at a time); base 10 takes seconds
(its computation is in the hypothesis). The Matveev dependency takes about 35 minutes the first
time (the part of it that the additive form needs). **Memory:** each certificate file needs 4 to 7 GB, so on a
16 GB machine build the certificate modules a few at a time (`lake build` runs as many in
parallel as there are cores, and more than three at once can exhaust memory).

The witnesses (`OrderlyFriedman/Cert5/Phase0.lean` to `Phase2.lean`) are generated by
`python scripts/export_cert5.py` (about 5 s; no dependencies); those of bases 6 and 7
(`OrderlyFriedman/Cert6/`, `OrderlyFriedman/Cert7/`) by `python scripts/export_slots.py 6 --write` (and `7`),
with the count tables, the slot lists and the growth vector; those of base 8
(`OrderlyFriedman/Pack8/`) by `python scripts/export_pack8.py --write`. Nothing in the scripts needs to be
trusted: they only propose, and Lean checks every witness and every table entry.

## What to read

Read `OrderlyFriedman/Defs.lean` by eye: it holds the rules, `OrderlyFriedman` and `HasDensityOne`.
Lean checks that the proofs prove the statement, not that the statement says what the paper
means. `OrderlyFriedman/Sanity.lean` tests the definitions on known terms (127, 343, 24576) and on the
rules (leading zeros, `0 ^ 0`, integer exponents).

### The hypotheses, for a reader

Bases 5, 6, 7 and 8 rest on nothing but Lean (with the Matveev dependency). Bases 9 and 10 rest
on their counts, stated as `Prop`s and taken as arguments of the theorem (never axioms). They are what a reader must check by hand,
alongside `Defs.lean`:

| Hypothesis | Used by | What it claims | Where its numbers come from | What to check |
|:--|:--|:--|:--|:--|
| `MatveevRational` (`Matveev.lean`) | **proved** (`matveevRational`, `MatveevProof.lean`); a hypothesis only of the theorems without `_proved` | Matveev's lower bound for `b₁ log α₁ + … + bₙ log αₙ ≠ 0`, rationals `αⱼ > 0`, `≠ 1` (Corollary 2.3 with `D = 1`) | Matveev 2000, *Izvestiya: Mathematics* 64:6, pp. 1217–1269; proved from `Matveev.matveev_additive_of_le` of lean-matveev-theorem | nothing here: the proof is checked; that repository's statement review covers Corollary 2.3 itself |
| `Base8Counts` (`Cert8.lean`) | **proved** (`base8Counts`, `Cert8Counts.lean`); a hypothesis only of `…_base8` and `…_base8_proved` | a `NestCert` for `357…` with `B = 64`, `zmin = 73`, `Bz = 64`, at least the counts of `Cert8/Tables.lean` (`tb8`, `tw8`, `ty8`) | `code/friedman/orderly_check.py` (exact Fractions); pairs `x ∤ U` by the tag rule | nothing here: the proof is checked |
| `Base9Counts` (`Cert9.lean`) | base 9 | the same with `B = 4096`, `zmin = 4097`, `Bz = 4001`, counts `tb9`, `tw9`, `ty9` | `code/data/certificate_b9_357.json` (`code/friedman/orderly_big.py`, fingerprints; counts can only come out low) | that `NestCert`'s fields say what the paper's value sets are (made by the piece's digits, `x` not a perfect power, `y ≠ 0`, ranges, disjoint across lengths, `x ∤ U`); then the counts are a computation anyone can rerun; also that fingerprint counts are lower bounds (`orderly_big`'s docstring and its check against `orderly_check`) |
| `Base10Counts` (`Main10.lean`) | base 10 | a `Ctx.Cert` for `357…` (value sets per piece, context sets per class) and, per start phase and length, a finite set of valid layouts (`Ctx.Valid`): at least `10.135^n` of them for infinitely many `n`, at most `3.2047^(2n)` ordered pairs with equal chains (`Ctx.Lay.chain`) for every `n` | the paper's exact check (`code/friedman/ctx_exact.py` on the 11/8 tables; results in `code/data/proof_b10_357/`): layouts beyond `10.1353^n`, pairs below `0.0762 · 3.2047^(2n)` per pair of phases | that `Ctx.Cert`'s fields say what the computation's sets are (members made by their digits, below `2^4096`, `x` not a perfect power, `U ≥ 1`, the exponent ranges, a context made around any tower) and that `Ctx.Lay` and `Ctx.Valid` are the family of [`operators.md`](notes/operators.md), section 2 (the Lean family may be larger: combos of any length); then the counts are the paper's Lemmas L and P (`operators.md`, sections 4 and 5) and the exact check. Making the layouts, the level bounds and the decoding (Matveev inside it) are proved in Lean |

The tables in `Cert8/Tables.lean` and `Cert9/Tables.lean` are generated by
`scripts/export_nest.py 8` and `scripts/export_nest.py 9`; only their first three lists (the
counts) are assumed. Everything computed from them (level tables, `y` options, growth vector, window) is
checked by the kernel.

| File | What it proves | Status |
|:--|:--|:--|
| `Defs.lean` | the statement | done |
| `Sanity.lean` | known terms and rules | done |
| `Makes.lean` | joining strings combines values; any string makes its own value | done |
| `Towers.lean` | Brand's towers: distinct integers from a run of the pattern; the count's recursion; layouts concatenate | done |
| `Infix.lean` | the infix: a window that makes a term whatever follows it; the value of a run of copies; constants from copies | done |
| `Positions.lean` | many positions give density 1 (a count of digit strings, no probability) | done |
| `Base5.lean` | the count for `234…`: 900 digits give more than `5^900` layouts | done (kernel) |
| `Cert.lean` | a checker for tower certificates, and its soundness: digits, value, `x ≥ 2`, not a perfect power (integer roots by bisection, checked), distinct values | done |
| `Cert5.lean`, `Cert5/` | the base-5 certificate: 16,147 witnesses `⟨L, x, e⟩`, the counts of the paper exactly | done (kernel) |
| `Decoding.lean` | the decoding lemma: `x^E u + y = x'^E' u' + y'` forces equal parts. Products by prime factorizations (`decode_products`); sums from an abstract lower bound for linear forms in logarithms (`LinFormBound`, a hypothesis that Matveev's theorem fills in), with `|y| < 2^T` for any `T` (`decode_sums`) | done |
| `Matveev.lean` | Matveev's theorem (rational case, Corollary 2.3) stated as `MatveevRational`, and the bound it gives the decoding lemma | done |
| `MatveevProof.lean` | `MatveevRational` proved, from Corollary 2.3 in lean-matveev-theorem (`Matveev.matveev_additive_of_le` with `K = ℚ`: `D = 1`, `χ = 1`, constant `(e/2) 30^(n+3) n^4.5 < 1.4 · 30^(n+3) n^4.5`; Mathlib's `logHeight₁` on `ℚ` is `ratHeight`) | done |
| `Proved.lean` | the main theorems of bases 6 to 10 with `matveevRational` plugged in (`…_proved`) | done |
| `Slots.lean` | slot certificates (`SlotCert`: the values of each piece used as `x`, `u`, `y`, `z`; pairs `u < x`), plain counts of layouts (`SlotCounts`, `slotCount`), and small helpers for the kernel's tables | done |
| `Threshold.lean` | the decoding thresholds made explicit from Matveev's theorem, with decimal bounds on `log 2` and `3^4.5`: past `E > 4 (3 + K (a + k))` the exponential beats Matveev's bound for any `y` up to `2^(E/2)` (`matveev_threshold`); `K < 2^56` below `2^64`, `K < 2^74` below `2^4096`; and the paper's sharper `2^78` for 4096-bit values (`matveev_threshold_4096`, margin 0.86%) | done |
| `SlotCheck.lean` | a slot certificate from checked witnesses (`SlotCert.ofWitnesses`), count tables checked against them (pairs `u < x` by one merge), the certificate as a nested one (`SlotCert.toNest`), and `nest_growth_of_witnesses`: at least `C₀ μ^n` distinct values from `n` digits | done |
| `Cert6.lean`, `Cert6/` | base 6 (`345…`): 25,250 witnesses, growth at rate `13/2 > 6` (`growth6`) | done (kernel) |
| `Cert7.lean`, `Cert7/` | base 7 (`3456…`): 40,159 witnesses, growth at rate `351/50 > 7` (`growth7`) | done (kernel) |
| `Main6.lean`, `Main7.lean` | the theorems for bases 6 and 7, given `MatveevRational` | done |
| `NestSlots.lean` | nested slots (bases 6 to 9): layouts by level with a nested `y`, levels separated by size (`level_step`, `level_sep`), decoding by level (`lv_unique`), the paper's count per level, every level above a cutoff counted at once, growth at every length (`nest_growth`), and the decoders for 64 and 4096 bits | done |
| `NestCheck.lean` | the step check (`StepOk`) and growth wrapper for nested certificates, and count tables checked entry by entry (`table_le_dpCount`) | done |
| `Cert8.lean`, `Cert8/` | base 8 (`357…`): the counts as the hypothesis `Base8Counts`; level table with its `y` options as a checked table (`locB`), growth step at `1601/200`, window, in small modules put together by `Cert8/All.lean` | done (kernel) |
| `Main8.lean` | the theorem for base 8, given `MatveevRational` and `Base8Counts` | done |
| `PackCheck.lean` | packed witnesses for base 8 (148 bits each): the program run on a stack of fractions (`run_sound`), a fast check for perfect powers (`notPowF_spec`), chunks with their counts by tag (`Ch.ok_spec`) | done |
| `PackCount.lean` | the nested certificate of the checked chunks (`packCert`), its sizes as digits of packed sums (`vs_card`), and the pairs `x ∤ U` counted from the tag counts (`go_eq`, `bad_le`, `card_w`) | done |
| `Cert8Counts.lean`, `Pack8/` | `Base8Counts` proved (`base8Counts`): 197,868 witnesses in 1,071 chunks, the totals, and every table entry | done (kernel) |
| `Proved8.lean` | the theorem for base 8 with no hypotheses | done |
| `Cert9.lean`, `Cert9/` | base 9 (`357…`, 4096 bits): the counts as the hypothesis `Base9Counts`; level table with its `y` options as a checked table (`locB`), growth step at `9001/1000`, window, in small modules put together by `Cert9/All.lean` | done (kernel) |
| `Main9.lean` | the theorem for base 9, given `MatveevRational` and `Base9Counts` | done |
| `Reduction.lean` | density 1 from counts along a subsequence of lengths: any copy count from `O(b log r)` copies (Horner), padding to whole copies, runs from any phase | done |
| `Ctx10.lean` | base 10's family: the certificate (`Ctx.Cert`: value sets per piece, context sets per class), layouts (`Ctx.Lay`: slot-free and slotted level 1, small and nested kinds), their values, chains and validity (`Ctx.Valid`) | done |
| `Ctx10Levels.lean` | base 10's level bounds: every valid layout of level `ℓ` lies in `[lo ℓ, hi ℓ]`, the ranges separated, `hi ℓ ≤ 2^(lo ℓ / 2)`; slot-free towers below slotted values (`Ctx.val_bounds`) | done |
| `Ctx10Makes.lean` | every valid layout is made by its digits (`Ctx.val_makes`): contexts around `x^E`, combos, nested `±λ` | done |
| `Ctx10Decode.lean` | decoding with contexts and levels: equal values give equal chains (`Ctx.decode`), slotted level 1 at the sharp threshold `2^78`, higher levels by `nestDecoder4096` | done |
| `Main10.lean` | the theorem for base 10, given `MatveevRational` and `Base10Counts` (layouts and equal-chain pairs per run, the paper's exact check); the second moment (`card_sq_le_pairs`) | done |
| `Main.lean` | the theorem, from the pieces; the asymptotic step (long runs have at least `count(900)^⌊c/300⌋` layouts, and `q² / ρ^q → 0`) | done |

## Two differences from the paper

1. **"Other than the single chunk `N`"** isn't quite right as a rule: `-(-N)` is another
   expression on the same digits with the value `N`. The code (`friedman/orderly.py`, `is_term`)
   asks for a binary operation at the top, so here a term needs **at least two chunks**.
2. **The infix needs no digit budget.** The paper writes the copy count `r = σ r₀` as
   `σ + … + σ`, which spends a fixed share of the window. That is why it needs
   `λ^((S-2)/S) > b` and the doubled block `357357`. Here `r = σ^(j σ)` is written as
   `S ^ (S + … + S)` with `j + 1` copies, so the overhead is `4b + 3ℓ + 2j + 14` copies (a
   vanishing share), and any growth rate above `b` is enough (`Infix.lean`). For a count that
   holds only along a subsequence of lengths (the paper's base 10), `r` is written in base `b`
   by Horner's rule instead, `O(b log r)` copies, so the block fits any length with the same
   vanishing overhead (`Reduction.lean`). Base 10 then needs no doubled block and no 10.0021
   step: the certified 10.0022 (here with a little room, 10.0017) is enough as it stands.

The paper also counts values that are "new" (not made by a shorter piece from the same phase).
The towers argument only needs the sets of one phase to be disjoint across lengths
(`TowerCert.disjoint`). That is weaker, so it is easier to certify.

## Citing

Citation data is in [CITATION.cff](CITATION.cff). Every release is archived on Zenodo:
[doi:10.5281/zenodo.25089648](https://doi.org/10.5281/zenodo.25089648) always resolves to the latest one, and each release has its own DOI
as well (v0.1.0: [doi:10.5281/zenodo.25089649](https://doi.org/10.5281/zenodo.25089649)). Once the paper is published, cite it too.

The base-10 tables are in this repository (`code/data/proof_b10_357/tables.npz`). The larger inputs
they were built from, the 8-digit contexts and the piece keys up to 10 digits (7.3 GB zipped), are
a separate Zenodo dataset: [doi:10.5281/zenodo.25091118](https://doi.org/10.5281/zenodo.25091118).

## License

Released under the [Apache License 2.0](LICENSE), the same license as Mathlib and
lean-matveev-theorem: you may use, modify and redistribute this work, including commercially,
provided you keep the copyright and license notice and mark the files you changed.
