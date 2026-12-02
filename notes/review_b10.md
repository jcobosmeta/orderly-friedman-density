# Review brief: A080035 has density 1 in base 10

This page is written for an outside reviewer (a person or another AI model) whose job is to **find a gap**. Read it as a claim to attack, not as a result to confirm. The full working notes are in [density.md](density.md); the code is in `friedman/`.

## The claim

A080035 (orderly Friedman numbers, also called "nice" Friedman numbers) is the set of N whose base-10 digits, **in their original order**, combine with `+ − × / ^`, brackets, unary minus and joining of adjacent digits into a nontrivial expression equal to N. Example: `1285 = (1 + 2^8) × 5`.

**Claim.** The natural density of A080035 is 1.

Status before this work: Brand proved density 1 for Friedman numbers in any order (2013), and for nice Friedman numbers in bases 2, 3 and 4 only ("On the density of nice Friedmans", arXiv:1310.2390). He showed his method can't work in base ≥ 28 and left bases 5 to 27 open. We claim bases 5 to 10. Bases 5 to 9 use simpler versions of the same steps; this brief covers base 10, which uses everything.

The proof is computer-assisted, and **the margin is thin**: we need a growth rate above 10 and the exact check gives 10.0022.

## The argument, step by step

For each step: what we claim, then what a reviewer should try to break.

### Step 1. Brand's infix construction, digits in order

Let `S = 357357` and `m = S S … S` (r = S·r0 copies). Every number with digits `x . m . 0…0 . y` (any digits before, k digits after m, of which the leading ones are zeros and the rest are y) is a term, via

`N = (x × 10^len(m) + m) × 10^k + 0 + … + 0 + y`.

Here x and y are used as plain numbers, and the constants (`10`, `len(m)`, m's own value `(10^len(m) − 1)/(10^len(S) − 1) × S`, `1`) come from blocks of copies of S, in the order the formula needs them: 121 copies, plus r0 for each of the two r's. The run left over, (S − 2)·r0 − 121 copies, makes k itself. So the count needs λ^((S − 2)/S) > 10, and 10.0022 gives 10.0021 (density.md, "The digit budget"). *Changed 9 Nov 2026 after referee report 1: the first version wrote `x × 10^(len(m) + k) + m × 10^k`, which uses k twice, and took s = 357, whose digit overhead would have cost too much.*

*Attack:* write the in-order expression out in full. Check that each constant can be made from copies of s with the digits in order (Brand's paper does this for any order; density.md says we checked it in order). Check the zeros between m and y, and the case where y has leading zeros. Check that k made by a run in the middle of m is consistent with where m sits.

### Step 2. Counting positions

If the leftover run (n digits of `357357…`, starting at some phase) can make K different positive integers k, then m works at K different positions inside N. If K grows faster than 10^n (more precisely, if for every ε there is a block m whose usable k-set is large compared with 10^len(m)), then all but a fraction ε of long numbers contain m at one of those positions, so the density is 1.

*Attack:* the windows for different k overlap. Is the probability argument sound with overlapping windows? (One fix: take a subset of the k values spaced at least len(m) apart. That loses a factor of about len(m), which is polynomial against exponential growth.) Note also that k is astronomically large, so N must have at least k digits. Density is a limit, so that should be fine, but check it. Finally, our counts give **limsup** growth (Step 6), not lim. Is "infinitely many n with K_n ≥ c·λ^n" enough for Brand's argument?

### Step 3. What we count: layouts

Instead of listing k values directly (impossible: they're towers like `x^(x'^(…))`), we count **layouts**: ways to cut an n-digit run of `357…` into pieces, each piece contributing one of the values it makes. Each layout's value is a positive integer:

- **Pieces**: substrings of `357357…`, fixed by the start phase (0, 1 or 2) and length L ≤ 11. For each piece we list every value its digits make (all expressions, digits in order), with values up to 4096 bits kept by fingerprints. We keep only values that are new for that start, meaning not made by a shorter piece from the same start.
- **Levels**: a level is `U · x^E + Y`. Here x is a piece value that is not a perfect power, and E is a lower-level value (big enough; see Step 4). U·T + Y is a **context**: the integer affine map that the digits just before x (the pre part) and just after E (the post part) make, with T standing for the tower. Contexts are built exactly, as 64-bit rationals, by `friedman/ctx_engine.py`. Example: `3 + T×5 − 7` gives (U, Y) = (5, −4).
- **Level 1** is `x^z` with z a single piece value that is large enough. The y part may be a **nested** lower-level value (±). The options in the counted variant are listed in `ctx_ops.OPTS`: combos (a u piece then a y piece past the context length), nested y, contexts, and "U-only contexts before a nested y".

*Attack:* for every layout shape, is the value really an integer made by the digits of the run, in order, with legal operations? Pay special attention to:

- contexts with division (`A/c`) at the post part, where U and Y must come out as integers;
- pre parts whose length isn't a multiple of 3, so x starts at a different phase than the level (r ≠ 0 in the code);
- the "U-only before a nested y" option.

### Step 4. The decoding lemma: equal values force equal chains

If `x^E·u + y = x'^E'·u' + y'` with x, x' not perfect powers, x ∤ u, x' ∤ u', all of x, u, y below the height bounds, and E, E' large, then x = x', E = E', u = u' and y = y'. The proof:

1. **Products** (y = y' = 0): prime-exponent vectors. If they aren't proportional, a 2×2 determinant bounds E; if they are proportional, x = x', because x is not a perfect power.
2. **Sums**: Matveev's lower bound for the linear form in logarithms of x', x, u'/u, against the upper bound `|Λ| ≤ 2^(B+1−E)`.

The constants are worked out in density.md ("Decoding lemma" and "The decoding lemma at larger heights": heights 4096 bits, E ≥ 2^78 needed (ratio 1.0086 there), and the product step needs E ≥ 2^25). Levels also separate by size: every h-level value lies above every (h−1)-level value. So two layouts with the same value have the same chain (x, U, Y at every level, the same E). The base-10 operators let a nested y have as many levels as E, so |y| < E can fail; the level bounds in density.md ("Nested y with as many levels as E") cover that case. *Added 9 Nov 2026 after referee report 1.*

*Attack:*
- Check Matveev's constant and its form for three numbers. Check the heights: here U and Y come from contexts (64 bits) while x has up to 4096 bits, and y can be a nested value. density.md argues |y − y'| < 2·max(E, E') is still fine.
- Check the level-separation induction with contexts (U up to 2^64 multiplies the tower).
- Check that "x ∤ U" is enforced or subtracted wherever the lemma needs it.
- Check the lower limit on E at level 2, which needs level-1 values ≥ 2^(2^4097).

### Step 5. The second moment

By Cauchy–Schwarz, `#distinct values ≥ (#layouts)² / #(ordered pairs of layouts with equal value)`. The diagonal counts as pairs. By Step 4, a colliding pair has the same chain, so the pairs are counted from **intersections**:

- how many x values two pieces share;
- how many contexts two context sets share;
- how many u and y values two pieces share;

all combined level by level, as a "pair operator" (`ctx_ops.pair_parts`). The pairs where x | U are subtracted (`BAD`, `BPu`), for exact x and U only. Intersections are taken on fingerprint keys, so they can only come out too high.

*Attack:* this is where we would most expect a counting error.

1. **Completeness.** Is every colliding pair counted? Two layouts with the same chain can have different piece lengths, different phases, and different pre/post splits, and the operator must sum over all of them.
2. **Consistency.** A layout excluded from the count (for example x | U) must have its pairs excluded too, or the pairs must be over-counted. Subtracting pairs for layouts that are still counted would be unsound.
3. **x | U corrections.** Are they subtracted only for layouts that really don't exist, and are they never subtracted twice?
4. **Shared n.** The second moment needs layouts and pairs at the same n.

### Step 6. The exact check

Layouts: at z = 1/μ with μ = 10.1353, the level operator passes `exceeds_one` (a positive vector v with A·v > v, exact rationals) at level 64, radius 1.00022. So limsup layouts_n^(1/n) ≥ μ.

Pairs: at s = 1/t with t = 3.2047, the pair generating function is finite. Levels up to 349 are computed exactly, rounded up. The tail is bounded by a super-solution (a matrix B with G1 + L_B(B) ≤ B entrywise). So pairs_n ≤ C·t^(2n).

Then μ/t = 3.16263 > √10 = 3.16228, so distinct values grow at least like 10.0022^n along a subsequence. Output: [proof_b10_357/exact_11_8.txt](../code/data/proof_b10_357/exact_11_8.txt).

*Attack:*
- Is the super-solution argument right? The y-factor at each level depends on lower levels, and the induction claims that B bounds them all.
- Is `exceeds_one` applied to a matrix with every entry > 0, as its lemma requires?
- The floats are converted with `Fraction(...).limit_denominator(1000)` and then a margin is applied. Check that nothing float-only remains in the inequality chain.

## Which way each approximation goes

| Approximation | Effect | Why it's safe |
|:--|:--|:--|
| Values past 4096 bits dropped | fewer layouts | a subset of layouts: Cauchy–Schwarz holds for any subset, if pairs are counted within a superset |
| Contexts past 64 bits dropped | fewer layouts | same |
| Values deduplicated by fingerprint key | layouts can only drop | two values sharing a key count once |
| Intersections by key | pairs can only rise | a shared key may hide two different values |
| x \| u for inexact values | bounded via valuation classes | `_agg_bad` takes the worst case (check this) |
| Floats → exact | μ lowered 0.005, t raised 0.002 | then everything is exact rationals |

## Code map

| Step | Files | Tests |
|:--|:--|:--|
| piece values (4096-bit fingerprints, certification of x, u, y) | `friedman/orderly_big.py`, `friedman/orderly_engine.py` | `tests/test_orderly_big.py`, `tests/test_orderly_engine.py` |
| 11-digit pieces out of core | `friedman/ctx_pieces_big.py` | rebuilt piece 357357357 identical to the in-memory build |
| contexts | `friedman/ctx_engine.py` | `tests/test_ctx.py` (`test_engine_matches_definition`) |
| intersection tables, x \| U counts | `friedman/ctx_tables.py`, `friedman/ctx_tables_big.py` | `tests/test_ctx.py` |
| layout and pair operators | `friedman/ctx_ops.py` | |
| exact check | `friedman/ctx_exact.py`, `orderly_base.exceeds_one` | |
| the run | `cloud/gcp_b10.sh` (about 15 h on 8 vCPUs, 128 GB) | |

## Checks a reviewer could run without our big machine

1. **Operator against definition, small sizes.** Take pieces up to 5 digits, contexts up to 4, a small cap. By brute force, list every layout of n-digit runs for n up to about 15. Represent each layout's value by its chain (allowed, by Step 4), and count layouts and colliding pairs exactly. Compare those numbers with the coefficients of z^n in the generating functions that `ctx_ops` builds from the same tables. This is the strongest single test of Steps 3 and 5, and it doesn't use our code beyond the tables. *Done 9 Nov 2026 (`friedman/ctx_bruteforce.py`, up to 14 digits, pairs for every pair of lengths): layouts match exactly, no pair is undercounted, and the 0.006–0.13% excess is exactly the x | U pairs across slot kinds; see density.md, "A brute-force check of the operators". An independent reimplementation is still welcome.*
2. **The small certificate.** 6-digit pieces and 5-digit contexts give distinct ≥ 9.15^n in minutes (density.md). Rerun it and perturb it: drop a context class, double a count, and see that the result moves the way it should.
3. **Rerun the exact step.** `python -m friedman.ctx_exact data/proof_b10_357/tables.npz 10` (from `code/`) takes 5 to 15 minutes; the run's tables are in the repository (36 MB).

## What we'd like back

For each of Steps 1–6: **sound**, **gap (fixable)** or **gap (fatal)**, with the reason. Include the smallest concrete counterexample or missing case you can find. Points where the write-up is too vague to check count as findings too.

## Referee report 1 (8 Nov 2026)

[referee_report_1.md](referee_report_1.md): no fatal gap. It found three fixable ones (the hash grouping of contexts, nested y with as many levels as E, the infix's digit budget) and a restart hazard in the table builder. All four are dealt with as of 9 Nov 2026: see density.md, "A referee's report" in "Contexts and a second moment". In short, the context hash turned out to be one-to-one on the run's 181 million context records (audit in [proof_b10_357/hash_audit_11_8.json](../code/data/proof_b10_357/hash_audit_11_8.json)), so the certified numbers stand. The code now groups contexts exactly, the decoding argument covers the same-level y, and the infix uses S = 357357 (rate 10.0021 after the digit budget).

Also since (9 Nov 2026): check 1 of "Checks a reviewer could run without our big machine", the brute-force comparison of the operators, has been done (`friedman/ctx_bruteforce.py`; layouts exact, pairs never undercounted, density.md "A brute-force check of the operators"), and a literature check found no earlier result ([literature.md](literature.md)).
