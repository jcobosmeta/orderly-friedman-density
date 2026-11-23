# ptp_lean

A Lean 4 formalization (with Mathlib) of the density proofs for orderly Friedman numbers
(OEIS A080035's rules), starting with **base 5**: the orderly Friedman numbers have natural
density 1. The paper's proof for base 10 is the goal; base 5 is the pilot. It uses the same
definitions and the same three steps (infix, positions, counting), and it needs neither
Matveev's theorem nor heavy computation.

## Checking it

```
lake exe cache get    # precompiled Mathlib (once)
lake build            # checks every proof; prints what the main theorem rests on
```

The last line of the build prints the axioms behind
`PtpLean.orderlyFriedman_density_one_base5`. When the formalization is finished, it should list
only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. While it is
unfinished, it also lists `sorryAx`.

## What to read

Read `PtpLean/Defs.lean` by eye: it holds the rules, `OrderlyFriedman` and `HasDensityOne`.
Lean checks that the proofs prove the statement, not that the statement says what the paper
means. `PtpLean/Sanity.lean` tests the definitions on known terms (127, 343, 24576) and on the
rules (leading zeros, `0 ^ 0`, integer exponents).

| File | What it proves | Status |
|:--|:--|:--|
| `Defs.lean` | the statement | done |
| `Sanity.lean` | known terms and rules | done |
| `Makes.lean` | joining strings combines values; any string makes its own value | done |
| `Towers.lean` | Brand's towers: distinct integers from a run of the pattern; the count's recursion; layouts concatenate | done |
| `Infix.lean` | the infix: a window that makes a term whatever follows it; the value of a run of copies; constants from copies | done |
| `Positions.lean` | many positions give density 1 (a count of digit strings, no probability) | done |
| `Base5.lean` | the count for `234…`: 900 digits give more than `5^900` layouts | **checked by the kernel**; the certificate's sets are still to come |
| `Main.lean` | the theorem, from the pieces; the asymptotic step (long runs have at least `count(900)^⌊c/300⌋` layouts, and `q² / ρ^q → 0`) | done |

## Two differences from the paper

1. **"Other than the single chunk `N`"** isn't quite right as a rule: `-(-N)` is another
   expression on the same digits with the value `N`. The code (`ptp/orderly.py`, `is_term`)
   asks for a binary operation at the top, so here a term needs **at least two chunks**.
2. **The infix needs no digit budget.** The paper writes the copy count `r = σ r₀` as
   `σ + … + σ`, which spends a fixed share of the window. That is why it needs
   `λ^((S-2)/S) > b` and the doubled block `357357`. Here `r = σ^(j σ)` is written as
   `S ^ (S + … + S)` with `j + 1` copies, so the overhead is `4b + 3ℓ + 2j + 14` copies (a
   vanishing share), and any growth rate above `b` is enough (`Infix.lean`). For base 10 this
   would turn the certified 10.0022 into the condition itself, with no 10.0021 step.

The paper also counts values that are "new" (not made by a shorter piece from the same phase).
The towers argument only needs the sets of one phase to be disjoint across lengths
(`TowerCert.disjoint`). That is weaker, so it is easier to certify.
