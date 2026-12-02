# A080035: how common are the terms?

As N grows, does the share of numbers that are orderly Friedman numbers go to 0, to 1, or to something in between? And how does the answer depend on the number base? Code: `ptp/orderly_base.py` (A080035's rules in any base, and the checks below), `ptp/orderly_engine.py` (the same value sets compiled) and `ptp/orderly_big.py` (past the 64-bit cap, by fingerprints); tests in `tests/test_orderly_base.py`, `tests/test_orderly_engine.py` and `tests/test_orderly_big.py`. Work of 5–6 Nov 2026.

## Short answer

| Base | Density | How we know |
|:--|:--|:--|
| 2, 3, 4 | **1, proved** | Michael Brand, 2013 ([arXiv:1310.2390](https://arxiv.org/abs/1310.2390)); rechecked here under A080035's rules |
| 5, 6 | **1, proved here** | Brand's method, with its one base-dependent lemma checked by computer (below). Brand left bases 5 to 27 open |
| 7, 8 | **1, proved here** | Brand's method with a stronger encoding of the counted values, `x^E × u + y` (below) |
| 9 | **1, proved here** | the same encoding with values up to 4096 bits, counted by fingerprints, and 10-digit pieces (below) |
| **10** | **1, proved here** | affine contexts around each tower and a second moment (distinct values ≥ layouts² / colliding pairs), with 11-digit pieces and 8-digit contexts: distinct values grow at least like 10.0022^n, checked exactly ("Contexts and a second moment" below) |
| 11 to 20 | open | |
| 21 and up | open | Brand's method **can't** work there (new bound; Brand's own was 28) |

The share of terms falling in our data (0.10%, 0.060%, 0.041% for 5, 6 and 7 digits) says nothing about the limit. In base 5 the density is proved to be 1, and its share falls too (1.0% at 3 digits, 0.6–0.7% at 5–6). The numbers that make the density 1 are astronomically long: in base 5 the repeated window inside them alone has more than 10^20 digits.

These are new results, checked by us only. Before using them in an OEIS comment or anywhere public, someone should reread the argument. Base 10 passes by a thin margin (10.0022 against 10, after the exact check's safety margins; 10.0021 after the infix's digit budget), and it rests on the most code. A referee's report (8 Nov 2026) found three gaps, all closed since ("Contexts and a second moment", below).

## Brand's proof, and where the order of the digits matters

Brand proved in 2013 that Friedman numbers (digits in any order, [A036057](https://oeis.org/A036057)) have density 1: "Friedman numbers have density 1", Discrete Applied Mathematics 161 (2013) 2389–2395. A readable version is his article "On the density of Friedman numbers" in *Parabola* 53(1), 2017. The idea, in three steps:

1. **An "infix" that works anywhere.** Take a digit string `s` and repeat it r times: `m = s s s … s`. Then every number of the form `x . m . 00…0 . y` (any digits x before, k digits after m: some zeros, then y) is a Friedman number:

   `(x × 10^len(m) + m) × 10^k + 0 + … + 0 + y`

   Every piece except x, the zeros and y comes from some of the copies of s: the `10`s, len(m), m's value (`(10^len(m) − 1)/(10^len(s) − 1) × s`) and k. Each copy of s can make a small constant (`s/s = 1`, `s − s = 0`, …), and the copies left over make k. (Until 9 Nov 2026 this page wrote `x × 10^(len(m) + k) + m × 10^k`, which needs k twice; one block of digits can't make both. A referee caught it.)

2. **Many k.** Different values of k put the window m at different places in N. If the leftover copies of s can make many different k, many windows are possible.

3. **Counting.** A long random number contains m at one of those windows unless it's very unlucky. If the number of possible k grows faster than 10^len(m), almost every long number has m at one of them: density 1.

Steps 1 and 2 work with the digits in order too. Brand says so for the "nice" Friedman numbers, which are A080035, and we checked the formula: x comes first, then the copies of s (each block of copies makes the piece the formula needs next), then the zeros and y.

**The digit budget.** The constants use up copies of s, so k gets only part of m, and the count has to beat 10^len(m), not 10^(digits of k). The loss is a fixed share of m, so it is paid with a longer repeated block. Take S = s repeated twice (S = 357357 for `357`; ℓ = 6 digits, so m is still a run of `357…`), and r = S·r0 copies of S. In written order the formula needs `10, ℓ, r` (for 10^(ℓr)), `10, ℓ, r, 1, 10, ℓ, 1` (m's value), `S`, then `10, k`. Each `1` is `S/S` (2 copies), each `10` ten of them added (20 copies), ℓ = 6 six of them (12 copies), and each r is r0 copies of S added. That is C = 4·20 + 3·12 + 2·2 + 1 = 121 copies, plus 2·r0 for the two r's, so k is made by a run of c_k = (S − 2)·r0 − 121 copies of S out of S·r0. If n digits of `357…` make about λ^n different k, the count beats 10^len(m) once λ^((S − 2)/S) > 10. For base 10, λ = 10.0022 gives 10.0021. With S = 357 itself the exponent would be 355/357 and 10.0022 would drop to about 9.87, so the longer block matters. (Any λ > b works this way in any base, with S long enough.) A run of a good length and phase is fitted to an allowed c_k at bounded cost: a few digits before and after it multiply k by a constant, and identities `S/S` (2 copies) or `S^(S−S)` (3 copies) fill whole copies; multiplying by a positive constant keeps different k different. The positions k can overlap; keeping only k at least len(m) apart loses a factor len(m), nothing against exponential growth, and the windows are then disjoint, so the events are independent (the referee's Step 2).

**The order is used only in step 3.** To show that s makes enough values of k, Brand takes s = 13 copies of each of the 959 radical-free numbers below 1000 (numbers that aren't perfect powers). He counts every *order* of these pieces: (959·13)! / (13!)^959 tuples, each encoded as a different tower `x1^x2^…`. That count is what beats 10^len(s). With the digits in order there is only one order, so the count falls to "how many values one digit string makes, in order". Brand's second paper, "On the density of nice Friedmans" (arXiv:1310.2390, 2013), works this out:

- In bases 2, 3 and 4, a repeated digit (`1`, `2`, `3`) already makes enough values. Density 1.
- In base 28 and above, no string can make enough, since n digits have fewer than 28^n expressions. The method fails there (which doesn't mean the density isn't 1).
- Bases 5 to 27, base 10 among them, were left open.

## The lemma, tested by computer

The lemma in our words: cut a long string of copies of s into pieces, and from each piece take one value that's a radical-free integer. Read the values as a tuple `(x1, x2, …)`; the tower `x1^x2^…` is a different number for every tuple, because a radical-free base and its exponent can be read back from the power. If the number of tuples grows faster than b^n for n digits, the lemma holds and the density is 1.

Brand used a repeated digit. We allow a repeated pattern, such as `234234234…`, because mixed digits make far more values: in base 10, `234567` makes about 95,000 values and `777777` only 13,000. For each start inside the pattern and each piece length L, `piece_counts` counts the radical-free values the piece makes that shorter pieces from the same start don't. That way each value tells where its piece ends, and the tuples form a prefix code, as Brand's argument needs. The number of tuples then grows like λ^n, with λ read off a small matrix (`tuple_growth`). The lemma holds when λ > b, and that check is exact: a positive vector v with M·v > v entry by entry (`exceeds_one`).

The value sets are capped (64 or 256 bits, numerator and denominator), so the counts are lower bounds: a pass is a proof, and a fail proves nothing.

| Base | Pattern | Pieces up to | Cap | λ, tuples per digit | Needs | Result |
|:--|:--|--:|--:|--:|--:|:--|
| 2 | `1` | 6 digits | 64 | 2.18 | > 2 | proved (Brand) |
| 3 | `2` | 6 | 64 | 3.18 | > 3 | proved (Brand) |
| 4 | `3` | 6 | 64 | 4.14 | > 4 | proved (Brand) |
| 5 | `3` | 6 | 64 | 4.15 | > 5 | not enough |
| 5 | `234` | 6 | 64 | 5.012† | > 5 | **proved** |
| 5 | `234` | 7 | 64 | 5.34 | > 5 | **proved** |
| 6 | `34` / `2345` / `345` | 7 | 64 | 5.20 / 5.58 / 5.63 | > 6 | not enough |
| 6 | `345` | 8 | 256 | 6.19† | > 6 | **proved** |
| 7 | `2456` / `23456` / `3456` | 7 | 64 | 5.65 / 5.75 / 5.84 | > 7 | not enough |
| 10 | `2357` | 5 / 6 / 7 | 64 | 4.96 / 5.47 / 5.85 | > 10 | far |

Rows marked † were rerun on 11 Nov 2026 after the `Fraction(k, 1)` fix (`orderly._combine` now stores `2 × 3/2` as the integer 3, so it can be an exponent). The fix only adds values, so the other rows, computed before it, are lower bounds and still stand.

```bash
python -m ptp.orderly_base --cert 5 234 --max-len 6 --encoding towers             # base 5: proved (~15 s)
python -m ptp.orderly_base --cert 6 345 --max-len 8 --cap 256 --encoding towers   # base 6: proved (~35–50 min, 1.4 GB)
python -m ptp.orderly_base --cert 10 2357 --max-len 7 --encoding towers           # base 10: λ = 5.85 (~5 min)
```

The counts behind the two new proofs (new radical-free values per piece length, from each start of the pattern), so they can be rechecked without rerunning:

- Base 5, `234`, cap 64: `[1, 3, 14, 80, 663, 4433]`, `[1, 3, 18, 89, 676, 4727]`, `[0, 3, 15, 83, 576, 4762]`. Spectral radius 1.010 (rerun 11 Nov 2026 after the `Fraction(k, 1)` fix; before it `[1, 3, 14, 80, 662, 4395]`, `[1, 3, 18, 89, 671, 4707]`, `[0, 3, 15, 83, 569, 4709]`, radius 1.006).
- Base 6, `345`, cap 256: `[1, 3, 17, 117, 962, 7963, 61051, 510944]`, `[0, 2, 19, 116, 1006, 8237, 59253, 512754]`, `[1, 3, 18, 120, 1032, 8261, 61405, 538789]`. Spectral radius 1.184 (rerun 11 Nov 2026 after the fix, 34 min; before it `[1, 3, 17, 117, 950, 7854, 59482, 491016]`, `[0, 2, 19, 113, 994, 8078, 57451, 491365]`, `[1, 3, 18, 120, 1019, 8147, 59873, 517525]`, radius 1.161).

**How fast λ grows with the longest piece.** Base 6, `345`, cap 256: 4.07, 4.82, 5.40, 5.81, 6.17 for pieces up to 4 to 8 digits (before the `Fraction(k, 1)` fix; 6.19 at 8 digits after it). The steps shrink slowly (0.75, 0.57, 0.42, 0.35). At this pace base 7 needs pieces of about 10 digits, and base 10 is far out of reach.

**Brand's tables, rechecked.** For base 2 our counts match his Table 1 exactly (0, 2, 1, 3, 7, 23 new values for 1 to 6 ones). For bases 3 and 4 ours are lower than his. In base 3, for example, `22` makes 8 (the chunk), 4 (`2+2`, `2×2`, `2^2`), 0 and 1, none of them radical-free, yet his table counts 1. Ours still pass, so his theorem stands.

**How long the numbers are.** In base 5 the lemma already holds for s = `234` repeated 9 times (27 digits: 1.2 × 5^27 tuples). But the infix repeats s at least s times (s read as a number, about 10^18), so the window m alone has more than 10^20 digits, and k must reach far beyond that. No search will ever see these numbers.

## A better encoding: every integer a piece makes

Brand's towers `x1^x2^…` use one radical-free value per piece and throw the rest away. Most of what a piece makes (non-radical-free integers, negative ones, values a shorter piece also makes) is wasted. The **slot encoding** (`slot_certificate`, 6 Nov 2026) uses them too. An encoded value is either a single piece value z, or

`x ^ E × u + y`, with the digits in the order x, then E's digits, then u, then y,

where x is a radical-free piece value, E is itself an encoded value, and u (a piece value ≥ 2 that x doesn't divide) and y (a nonzero piece value) are optional. So the encodings nest: `x1^(x2^(…)·u2 + y2)·u1 + y1`.

**Decoding lemma.** Let every piece value be below 2^B (B = 64 here, the cap). Suppose `x^E·u + y = x'^E'·u' + y'`, where x, x' aren't perfect powers, x ∤ u and x' ∤ u', 1 ≤ u, u' < 2^B, |y|, |y'| < 2^B, and E, E' ≥ 2^(B+9). Then x = x', E = E', u = u' and y = y'.

*Products first: if y = y' = 0* (in fact for any E, E' ≥ 2B²). Write the prime exponents of x, x' as vectors a, a'. For every prime p, `a_p·E + v_p(u) = a'_p·E' + v_p(u')`, and 0 ≤ v_p(u), v_p(u') < B.
- If a and a' aren't proportional, two primes p, q give a nonzero determinant `a_p·a'_q − a_q·a'_p`. Solving the two equations gives `E ≤ B·(a'_p + a'_q) < 2B²`: impossible.
- If they are proportional, they are equal: a number that isn't a perfect power has exponents with no common factor. So x = x'. Then u' = u·x^(E−E'), and E ≠ E' would make x divide u or u'. So E = E' and u = u'.

*Then sums.* Suppose `x^E·u ≠ x'^E'·u'`. Their difference is y' − y, below 2^(B+1), so `Λ = x'^E'·u'/(x^E·u) − 1` satisfies `0 < |Λ| ≤ 2^(B+1−E)`. Matveev's theorem (2000) on linear forms in logarithms bounds it from below for three rational numbers x', x, u'/u with exponents E', −E, 1, all of height at most B·log 2: `log|Λ| > −1.44·10^11 · (B log 2)^3 · (1 + log max(E, E'))`. For B = 64 that is −1.25·10^16·(1 + log max(E, E')), and E' < B·(E+1) + 2. With E ≥ 2^73 the upper bound `(B + 1 − E)·log 2` is far below it. Contradiction, so `x^E·u = x'^E'·u'`, and the product case finishes the proof.

**What is counted.** The values that decode cleanly are: single pieces z (below 2^64); "level 1", `x^z` with z ≥ 73 a single piece and no slots (at most 2^(64·2^64)); and higher levels, whose exponent E is a level-1 or higher value. Every higher-level value is at least 2^(2^73), above every level-1 value, so the three kinds never collide. Inside level 1, `x^z = x'^z'` already forces x = x' and z = z' (x isn't a perfect power); inside the higher levels the lemma applies (E ≥ 2^73). Each piece value is new for its start, so values also tell where each piece ends, and the whole layout can be read back from the number. So distinct layouts give distinct k, and Brand's argument goes through with them.

**Counting.** The layouts follow a nesting rule: x, then a nested value, then optional u and y. So their number grows like λ^n, where λ > b exactly when a linear map on P×P matrices (P = pattern length) has spectral radius above 1 at z = 1/b (`slot_operator`, a P²×P² matrix). When no x divides any u, that radius is ρ(M_x)·ρ((I + M_u)(I + M_y)): Brand's matrix times a factor from the slots. The pairs where x divides u are subtracted exactly (`xu_pairs`, which factors every u). As before, the check is exact (a positive vector with A·v > v).

| Base | Pattern | Pieces up to | Encoding | Spectral radius (needs > 1) | Result |
|:--|:--|--:|:--|--:|:--|
| 7 | `3456` | 6 digits | slots (passes at level 2) | 1.244† | **proved** |
| 8 | `34567` | 7 | slots | 0.75 | not enough |
| 8 | `357` | 6 | nested sums | 0.85 | not enough |
| 8 | `357` | 7 | nested sums (passes at level 7)† | 1.010 | **proved** |
| 8 | `257` | 7 | nested sums (passes at level 17) | 1.008 | **proved** |
| 9 | `357` | 6 | nested sums | 0.46 | not enough |
| 9 | `345678` | 7 | slots | 0.40 | not enough |
| 10 | `357` | 6 | nested sums | 0.33 | not enough |
| 10 | `2357` | 7 | slots | 0.32 | not enough |

† Rerun on 11 Nov 2026 after the `Fraction(k, 1)` fix (before it: 1.233 for base 7; base 8 `357` passed at level 8 with 1.021). The other rows predate the fix, which only adds values, so they are lower bounds.

```bash
python -m ptp.orderly_base --cert 7 3456                  # base 7: proved (~20 s)
python -m ptp.orderly_base --cert 8 357 --max-len 7       # base 8: proved (~4 min)
```

The growth per digit of the slot encoding, with pieces up to 7 digits, is about 7.6 in bases 8, 9 and 10 alike (7.61, 7.58, 7.62): it measures what digit strings make, which hardly depends on the base. It rose by about 0.35 per extra piece digit. Base 9 would need pieces of about 9 digits, which is beyond pure Python (tens of millions of values per string); base 10 would need far more.

**Nested sums.** The y slot can hold more than a piece value. Each level is an exponentiation, so values with more levels are far bigger: every h-level value is above every (h−1)-level value. (The 1-level values lie between 2^(B+9) and 2^(B·2^B); by induction each level's smallest value is at least 2 to the power of the previous level's smallest, and its largest at most 2^(B·(previous largest) + B + 1), so the ranges never meet.) So y may be ± any encoded value with fewer levels than E: then |y| < E, and the same Matveev argument decodes `x^E·u + y`, now with |y − y'| < 2·max(E, E'). The sign and the number of levels of y are read off its size.

With this, the count is no longer a plain power of one matrix. Let G_h be the counts of h-level values (P×P, as generating functions at z = 1/b). Then G_h = op(G_(h−1)), where the y factor is `I + M_y + 2·(G_1 + … + G_(h−2))` and grows with h (`nested_certificate`). Once the map at some level has spectral radius above 1, and G_(h−1) has no zero entry, the counts grow without end and λ > b. In base 8 (`357`, 7 digits) the radius climbs 0.86, …, 0.94, 0.98 and passes 1 at level 7 (level 8 before the `Fraction(k, 1)` fix). The G_h are rounded down along the way; everything is nonnegative, so that only weakens the bound.

## A compiled engine: pieces of 8 to 10 digits

`ptp/orderly_engine.py` builds the same value sets with numba. A set is closed under negation, so it keeps only its nonnegative half, as pairs of uint64 (numerator, denominator); the 64-bit cap is exactly what a uint64 holds. Sums and products go through exact 128-bit intermediates and are reduced before the cap test, results are deduplicated in a hash set, and the top piece is built as integers only (pairs that can't give an integer are skipped). The x | u pairs are counted by factoring every u (compiled Miller–Rabin and Pollard–Brent). A 7-digit set takes about a second instead of 40, and the whole 9-digit certificate about 5 minutes (10 digits: 34 minutes, 6.6 GB).

**A bug in the Python sets, found on the way.** `orderly._combine` keeps a + b and a × b unnormalized, so two fractions that sum to an integer stay a `Fraction(k, 1)`. Such a value is then skipped as an exponent (`type(b) is int`) and as an integer in the counts. So the Python sets are slightly too small: on 296 random strings they lack values on 20 and integers on 89 (`357357` in base 9: 17,672 integers instead of 18,185). The certificates only got weaker from this, so bases 5 to 8 stand. The engine builds the normalized closure and matches a normalized copy of the Python reference on every test string (`tests/test_orderly_engine.py`). `orderly_fast.py`, behind the base-10 b-file, has the same `_combine`. Checked 10 Nov 2026 below 10^6: with `_combine` normalizing sums and products (`_norm(a + b)`, `_norm(a * b)` in both modules), `orderly_fast --digits 2-6` gives the same 648 terms as the approved b-file. The 7-digit list (b-file below 10^7) isn't rechecked yet: the same patch with `--digits 7 --cap3 96` (~3.7 h on 8 jobs).

Results (nested sums, cap 64; "λ" is the slot encoding's growth per digit, which must pass the base):

| Base | Pattern | Pieces up to | Spectral radius (needs > 1) | λ (needs > base) | Time, peak memory |
|:--|:--|--:|--:|--:|:--|
| 9 | `357` | 6 digits | 0.465 | 7.47 | 20 s |
| 9 | `357` | 7 | 0.506 | 7.71 | 11 s |
| 9 | `357` | 8 | 0.543 | 7.89 | 49 s, 0.3 GB |
| 9 | `357` | 9 | 0.577 | 8.03 | 5 min, 1.0 GB |
| 9 | `357` | 10 | 0.603 | 8.12 | 34 min, 6.6 GB |
| 9 | `257` | 8 / 9 | 0.522 / 0.549 | 7.81 / 7.94 | 4 min, 0.8 GB (9 digits) |
| 9 | `57` | 8 / 9 | 0.486 / 0.498 | 7.61 / 7.70 | 1.5 min, 0.4 GB (9 digits) |
| 10 | `357` | 6 / 7 / 8 / 9 | 0.327 / 0.342 / 0.354 / 0.363 | 7.52 / 7.75 / 7.93 / 8.07 | 4 min, 0.9 GB (9 digits) |

```bash
python -m ptp.orderly_engine --cert 9 357 --max-len 9    # base 9: radius 0.577 (~5 min)
```

**Base 9 is out of reach at cap 64.** Each extra piece digit adds less to the radius (0.041, 0.037, 0.034, 0.026 from 6 to 10 digits), and the steps in λ shrink too (0.24, 0.18, 0.14, 0.10); λ would have to pass 9. The integers a piece makes grow about ×7 per digit (new positive integers of `357…` pieces: 59,000, 430,000, 3.2 million and 21 million at 7 to 10 digits), and the encoding can't grow much faster than that. Longer pieces don't fit either: 11-digit pieces need the full value sets of 10-digit strings, about 550 million values (9 GB) each. So at cap 64 base 9 needs more than longer pieces. A bigger cap does it (next section).

**A larger cap for y alone doesn't close the gap either.** The y slot needs no 64-bit cap: Matveev's heights involve only x, x' and u/u', so with E ≥ 2^73 a y of up to ~2^60 bits still decodes (only x, u and the level-1 `x^z` keep cap 64). We tested what that could give by scaling the cap-64 y-counts of base 9, `357`. With the gains measured at cap 4096 in base 10 (×1.5, ×1.8, ×2.3 at 5, 6, 7 digits) extended by ×1.3 per digit, the radius goes from 0.577 to 0.64 at 9-digit pieces. To pass 1, the y-counts of the longest pieces would have to be about ×25 (the top two lengths) to ×45 (the top length alone) their cap-64 values, at 9- and at 10-digit pieces alike, against ×4–5 expected.

## Past the 64-bit cap: fingerprints

At cap 64 the radius grows by less each digit, and the integers a piece makes grow only about ×7 per digit. With a bigger cap they grow faster: in base 9 (`357`), cap 4096 gives ×1.24, ×1.50, ×1.85 more radical-free integers than cap 64 at 5, 6, 7 digits, and the gap widens with length. And almost all of the radius comes from x (scaling only u and y barely moves it).

**The decoding lemma at larger heights.** Nothing in the lemma needs the cap to be 64. Let x, x' be below 2^Bx, u, u' below 2^Bu and |y|, |y'| below 2^By. Matveev's bound for x', x, u'/u becomes log|Λ| > −1.432·10^11 · (Bx ln 2)² (Bu ln 2) · (1 + log B'), with B' = max(E, E') ≤ Bx·E + Bu + 2. With Bx = Bu = By = 4096 that is −3.3·10^21 · (1 + log B'). The upper bound is log|Λ| ≤ −(E − By − 2) ln 2 (|y − y'| < 2^(By+1), and going from |ratio − 1| to |log ratio| costs a factor 2), and it beats Matveev's for every E ≥ 2^78, the threshold the code uses (`orderly_big.matveev_bits`; this page said 2^80 until 9 Nov): at E = 2^78 the two sides are 2.095·10^23 and 2.077·10^23, a ratio of 1.0086 (3.9 at 2^80). The product step needs E ≥ 2·Bx·Bu = 2^25. The levels must still separate: single piece values used as y lie below 2^By, so level 1 is x^z with z ≥ By + 1 = 4097, and z < 2^4000 keeps level 1 below 2^(2^4012), under level 2 (at least 2^(2^4097)). Inside level 1, the slot-free x^z keep z < 2^63, so they stay below 2^(2^75), and the slotted ones (`U·x^z + Y`) have z ≥ 2^78, so they lie above it. The exponents E of level 2 and up are then at least 2^4097.

**Nested y with as many levels as E (base 10).** The base-9 certificates let a nested y have fewer levels than E (y over levels ≤ h − 2 in `nested_certificate`), as in "Nested sums" above. The base-10 operators (`ctx_ops`) also allow y with **as many** levels as E (y over levels ≤ h − 1). Then |y| < E is false in general: `3^(5^(73^5)) + 7^(3^57)`, from `357357357` in order, has E = 5^(73^5) (a slot-free level-1 value) and y = 7^(3^57) (a slotted one), and y > E. A referee found this ([referee_report_1.md](referee_report_1.md), 8 Nov 2026) with a repair that keeps the counted family; we checked it. Bound the h-level values by

   a_1 = 2^4097, b_1 = 2^(2^4013), a_(h+1) = 2^(a_h − 1), b_(h+1) = 2^(4096·b_h + 4098).

Level 1 lies in [a_1, b_1]: slot-free x^z ≥ 2^4097, slotted U·x^z + Y ≤ 2^4096·2^(4096·2^4000) + 2^4096. A level-(h+1) value U·x^E + Y has E in [a_h, b_h], U and x below 2^4096, and |Y| ≤ b_h (a piece, a context's Y, or ± a nested value of any level up to h). So it lies between 2^E − b_h and 2^(4096·b_h + 4096) + b_h, inside [a_(h+1), b_(h+1)] as long as b_h ≤ 2^(a_h/16). That holds at h = 1 (2^4013 ≤ 2^4093) and carries over, because 4096·b_h + 4098 ≤ 2^(a_h − 5). It also gives b_h < a_(h+1): levels never overlap, a value's level is read off its size, and so is whether a y is nested (at least 2^4097) or a piece or a context's Y (below 2^4096), and its sign. (Pairs where one side's Y is a piece and the other's a context's Y are counted by the CUY tables.) Decoding at level h + 1: if U·x^E + Y = U'·x'^E' + Y' with U·x^E ≠ U'·x'^E', then 0 < |U'·x'^E'/(U·x^E) − 1| ≤ 2·b_h/2^E ≤ 2^(1 − 15E/16), and max(E, E') ≤ 4096·E + 4098. Matveev's bound involves only x, x' and U'/U (still at most 4096 bits each), about −3.3·10^21·(1 + log(4096·E + 4098)), which is hopeless against −(15E/16 − 2)·ln 2 for E ≥ 2^4097. So U·x^E = U'·x'^E', the product step gives x = x', E = E', U = U', then Y = Y', and induction on the levels decodes E and Y. The counted family stays as it was; only the written argument was too narrow.

**Fingerprints.** Exact 4096-bit arithmetic on tens of millions of values per string is out of reach, but a lower bound is enough. `ptp/orderly_big.py` keeps each value as

- its residues mod two primes P1 = 8608456956238879741 and P2 = 3820166308847648761 (the key: different keys are different values, so a count can only come out low; P − 1 is divisible by every prime up to 47, resp. 43);
- its residues mod M = 3^5·5^3·7^2·11·13·…·41 and mod 2^64, when the denominators allowed them;
- the exact value as two uint64 when it fits (exponents must be exact);
- upper bounds on log2 of its numerator and denominator (the cap applies to these, so every value kept is a value of the string with every intermediate below the cap), a lower bound on log2 |v| for integers, and an "integer" flag set only when proved.

A set stores one of v, −v (the one whose residue mod P1 is at most P1/2). At cap 64 this gives exactly the exact engine's sets; at caps 256 and 4096 every record was checked against exact Python integers (all genuine, every flag and bound right, 99.98–100% of the values found).

**Certifying slot values.** u needs |u| ≥ 2 (residue not 0 or ±1) and y ≠ 0 (a nonzero residue). x must not be a perfect power: for each prime k ≤ log2 |x|, x = c^k is ruled out by a valuation v_p(x) (p = 2, 3, 5, 7) that k doesn't divide, or for k ≤ 47 by a k-th power residue test mod P1, P2 or a small prime of M (for k = 2 only primes 1 mod 4, since the sign of the stored representative is unknown), or for k ≥ 53 by the list of all c^k below 2^1024 (a million keys). This certifies 99.3% of the true radical-free integers. The x ∤ u pairs: exact ones by factoring, the others from valuations (x ∤ u when some v_p(x) > v_p(u)) and sizes (|u| < |x|), counted by classes; brute force on small cases confirms it never overcounts.

**Long pieces.** A 10-digit piece needs the values of its 9-digit sides, about 100 million each. They are streamed in chunks instead of stored, keeping only integers and exact values (nothing else can lead to a proved integer), and the 10-digit piece's integers are built in slices of the key space, two at a time.

Results, base 9, pattern `357`, cap 4096 (x, u and y up to 4096 bits):

| Pieces up to | Spectral radius (needs > 1) | Cap 64, for comparison | Time, peak memory |
|--:|--:|--:|:--|
| 6 digits | 0.514 | 0.465 | 1 min |
| 7 | 0.598 | 0.506 | 1.5 min |
| 8 | 0.705 | 0.543 | 2 min, 1 GB |
| 9 | 0.868 | 0.577 | 40 min, 13 GB (before the memory fixes) |
| 10 | **1.008**, passes at level 10 | 0.603 | 1 h 45 min on 2 threads, 12.7 GB |

**Base 9 is proved**: the lemma holds, so A080035's rules in base 9 give density 1. The exact check passes at the 10th level of nesting (0.775, 0.824, …, 0.988, 1.008). Unlike every cap-64 run, the radius rose faster with each digit (+0.08, +0.11, +0.16, +0.14): a 10-digit piece makes about 87 million new integers (×8.7 on 9 digits), 65 million of them certified x.

```bash
python -m ptp.orderly_big --cert 9 357 --max-len 10 --no-level1-slots --save sequences/A080035/certificate_b9_357.json   # ~2 h, 13 GB
python -m ptp.orderly_big --recheck sequences/A080035/certificate_b9_357.json                           # the exact step alone, seconds
```

**Level 1 with slots: a second, cheaper certificate.** A single piece value can also be an exponent with slots, x^z·u + y, as long as z is large enough for Matveev's bound: at heights 4096 that is z ≥ 2^78 (`matveev_bits` computes it for any heights; at 16384 it would be 2^85). These values lie between the slot-free level 1 (now x^z with 4097 ≤ z < 2^63, all below 2^(2^75)) and level 2 (at least 2^(2^4097)), so the levels still separate. At 7 digits this adds little (radius 0.598 → 0.615), but near the threshold the nesting feeds on itself: with 9-digit pieces the radius goes from 0.868 to **1.0015**, passing at level 18 (4 minutes, 1.2 GB). So base 9 also follows from 9-digit pieces: [certificate_b9_357_9digits.json](certificate_b9_357_9digits.json). With both, 10-digit pieces and level-1 slots, it passes already at level 6 (radius 1.0186; growth λ* = 9.19 against the 9 needed, the widest margin of the three): [certificate_b9_357_10digits.json](certificate_b9_357_10digits.json) (1 h 40 min, 12.3 GB).

```bash
python -m ptp.orderly_big --cert 9 357 --max-len 9 --save sequences/A080035/certificate_b9_357_9digits.json   # ~5 min
python -m ptp.orderly_big --cert 9 357 --max-len 10 --save sequences/A080035/certificate_b9_357_10digits.json  # ~1 h 40 min
python -m ptp.orderly_big --cert 9 357 --max-len 10 --no-level1-slots --save sequences/A080035/certificate_b9_357.json   # ~2 h
```

The counts behind it are in [certificate_b9_357.json](certificate_b9_357.json): for each start h and length L the number of certified x, of y (both signs), of level-1 exponents, and W for every pair of pieces. `--recheck` reruns only the exact matrix step on them. New x per piece, by length 1 to 10:

- h = 0: 1, 2, 18, 147, 1269, 11045, 91667, 857569, 7620098, 65012079
- h = 1: 1, 4, 19, 149, 1308, 11642, 94556, 865665, 8028096, 66269692
- h = 2: 1, 3, 22, 145, 1326, 11463, 91836, 877419, 7955613, 64418164

**What to recheck before any public claim.** The proof now rests on more code than the earlier bases: the fingerprint engine (every record is a real value: tested against exact big integers, and at cap 64 identical to the exact engine), the certification of x (every k up to log2 x excluded), the x ∤ u count (tested against brute force), streaming (tested against full sets), and the decoding lemma at heights 4096 with the level ranges above. Each is checked by tests in `tests/test_orderly_big.py`, but a second, independent implementation of the counts would make it much stronger.

**Base 10** with the same machinery: radius 0.349, 0.377, 0.437 and 0.462 for pieces up to 6, 7, 9 and 10 digits (base 9: 0.514, 0.598, 1.0015 with 9). See the next section for why.

## How far can this method go?

One number sums up a run: λ*, the growth per digit of the counted encodings, i.e. the x for which the nested certificate's radius at z = 1/x is exactly 1 (`orderly_base.nested_growth`). The lemma holds in base b when λ* > b. It barely depends on the base (base 9 and base 10 counts give 8.95 and 9.00 at 9-digit pieces), so one table covers every base. Pattern `357`:

| Pieces up to | cap 64 | cap 4096 | cap 4096, level-1 slots |
|--:|--:|--:|--:|
| 6 digits | 7.98 | 8.18 | |
| 7 | 8.20 | 8.50 | 8.58 |
| 8 | 8.37 | 8.76 | |
| 9 | 8.49 | 8.95 | 9.04 (base 10 counts: 9.08) |
| 10 | | 9.10 | 9.19 (base 10 counts: 9.23) |

**Base 10 is out of reach of this method as it stands.** The steps shrink by about a quarter each digit (cap 4096: +0.32, +0.25, +0.20, +0.15). A model makes that precise: keep every count of the 10-digit pieces and let the counts of longer pieces grow by a constant g per digit. Then λ* tends to 9.76 for g = 8.3 (the base-10 counts' last step), 9.87 for g = 8.7 and 9.97 for g = 9.0; base 10 needs g ≈ 9.25 kept up over pieces of about 30 digits. Longer pieces alone won't do. Base 10 with the same machinery gives radius 0.437 at 9-digit pieces and 0.462 at 10 (cap 4096, level-1 slots; 1 h 40 min, 12.8 GB), against 1.0015 for base 9 at 9 digits.

What we tried, and what each is worth in λ* (at 7–10-digit pieces):

- a bigger cap: 16384 and 65536 give the same λ* as 4096 (8.50 at 7 digits);
- level 1 with slots: +0.08 to +0.09 (decisive in base 9, where it tips the nesting over 1);
- y ranging over levels up to h − 1 instead of h − 2 (also sound: a level-(h−1) value is still tiny next to x^E): +0.02;
- other digit patterns: `3567` +0.02 over `357` at 6 digits, the others lower;
- the u slot holding a lower-level product x2^E2·U2 (decodable: E dwarfs E2, so the product step still forces x = x', and Matveev's bound loses only a factor of about E2): at most +0.09, even ignoring the cost of certifying x ∤ U (not built);
- perfect powers as x: if every u could also be an x, λ* would be 8.99 instead of 8.50 at 7 digits. But a big perfect power is almost always a^e with a at the start of its piece (the digits stay in order), so its root is already an x of a shorter piece from the same start, and counting the power too would collide with it (c^i to the E1 equals c^j to the E2 when i·E1 = j·E2). The gain isn't there to take.

**What limits λ*.** The encodings can only use integers (k counts positions). At z = 1/b a piece of length L weighs about (g/b)^L, where g is how fast the new integers of a piece grow per digit; the slots and the nesting add a bonus on top. At cap 4096 the new integers ≥ 2 of `357…` pieces (start 0) are 1756, 14260, 120271, 1.08 million, 9.3 million and 81.5 million for 5 to 10 digits: ×8.1, ×8.4, ×8.9, ×8.7, ×8.7 per digit, while all values grow about ×12. So λ* ≈ g + 0.4: base 9 works because 8.7 + 0.4 > 9, and base 10 would need the integers of long strings to grow by about 9.6 per digit. A bigger cap raises g a little (+9% integers at 9 digits with cap 16384); nothing we can list shows g approaching 9.6. Settling base 10 this way needs a new idea: a way to count the integers of much longer strings without listing them, or a construction other than Brand's.

**Upper limit.** No count of this kind can work in base 21 or more (n digits make at most about 20.02^n values, "Why base 10 is hard" below). Between 10 and 20 the question stays open.

## Contexts and a second moment: base 10 proved

Two new ideas (6 Nov 2026) take base 10 from λ* = 9.23 to 9.95. With 11-digit pieces (7–8 Nov) the floats give 10.025, and the exact check proves that distinct values grow at least like 10.0022^n: **density 1 in base 10** (results at the end of this section).

**1. Contexts.** In a level `U·x^E + Y`, U and Y came from one u piece and one y piece after E. Any digits around the tower can serve: a *context* is the map T ↦ U·T + Y that the digits before x (the pre part, p digits) and after E (the post part) make when T stands for x^E. For example `3 + T×5 − 7` gives (5, −4) and `(T×6 + 3)/3` gives (2, 1). The value is still U·x^E + Y with U and Y integers, so the decoding lemma reads back x, E, U and Y. Every step outward from T uses the value c of the next piece: on the right A ± c, A·c, A/c, on the left c ± A, c·A (the same maps, without the division). `ptp/ctx_engine.py` builds them exactly (64-bit rationals) for every start phase, pre-length class r = p mod 3 and post phase, new for each length m: 17.4 million new integer contexts with m = 7, in 4 minutes. The engine matches a direct implementation of the definition (`tests/test_ctx.py`).

With p a multiple of 3, x starts at the level's own phase, and the decoding goes through as before: λ* 9.38 (pieces up to 10 digits, contexts up to 7). With p = 1 or 2 (mod 3), x starts at another phase, and the decoder can't tell which: long strings pad freely (`(3 + 5 − 7)^3 = 1` swallows four digits), so almost every short x value and short context is made from every phase. Making x values phase-exclusive throws away 92% of their weight.

**2. A second moment instead of exact decoding.** We don't need every layout to give a different value, only many different values:

`distinct values ≥ layouts² / (pairs of layouts with the same value)`   (Cauchy–Schwarz).

By the decoding lemma, two layouts with the same value have the same chain of numbers (x, U, Y at every level, the same E), so the pairs are counted by a *pair* operator built from intersections: how many x values two pieces share, how many contexts two context sets share, and so on (by keys, so intersections can only come out high). Pairs where x divides U are subtracted (such layouts don't exist), for exact x and U only. If layouts grow like μ^n and pairs like ρ^n, distinct values grow at least like (μ²/ρ)^n, and the lemma holds when μ²/ρ > b.

The check is exact: the layout count by the nested certificate's argument (exceeds_one at z = 1/μ), the pair count by computing the first few hundred levels exactly (rounded up) and bounding the rest by a super-solution. `ptp/ctx_exact.py` runs it; on a small test (6-digit pieces, 5-digit contexts) it proves distinct values ≥ 9.15^n.

Results, base 10, pattern `357`, pieces up to 10 digits (values up to 4096 bits), contexts up to 7 digits (floats; [contexts_b10_357.json](contexts_b10_357.json)):

| Layouts | μ (layouts) | ρ (pairs) | μ²/ρ (distinct) |
|:--|--:|--:|--:|
| pre length a multiple of 3 only | 9.379 | 9.402 | 9.355 |
| all pre lengths | 9.975 | 10.042 | 9.907 |
| all pre lengths, and U-only contexts before a nested y | **10.030** | 10.148 | **9.914** |
| (same, without the u-then-y pairs past 7 digits) | 9.980 | 10.097 | 9.863 |
| (same, without nested y) | 9.563 | 9.655 | 9.471 |

With contexts up to 8 digits (150.8 million new ones at m = 8, 31 min, 4.2 GB; tables by `ptp/ctx_tables_big.py` in 1.8 h, under 11 GB):

| Layouts | μ (layouts) | ρ (pairs) | μ²/ρ (distinct) |
|:--|--:|--:|--:|
| pre length a multiple of 3 only | 9.385 | 9.407 | 9.364 |
| all pre lengths | 10.014 | 10.085 | 9.943 |
| all pre lengths, and U-only contexts before a nested y | **10.068** | 10.188 | **9.950** |

The layouts grow faster than 10^n, but collisions cost about 0.12 in every variant, so with 10-digit pieces distinct values are shown to grow only like 9.95^n. The 0.12 sits in the core (x values and contexts from different classes making the same value), not in the optional parts. Going from 6- to 7-digit contexts added about 0.07, from 7 to 8 digits 0.036: the gains halve, so longer contexts alone head for about 9.99, just short.

**11-digit pieces close the gap.** The new integers of a piece grew about ×9.5 from 10 to 11 digits (87.0 million to 831 million for the pieces starting on 7), against ×8.7 per digit before. Each 11-digit piece makes about 820 million integers (630 million certified x, 770 million u), too many for 16 GB: `ptp/ctx_pieces_big.py` builds them out of core, in key-space slices saved as they finish, with the keys merged into one sorted file per class. It ran on a cloud machine (8 vCPUs, 128 GB, `cloud/gcp_b10.sh`): 7.5 h for the three pieces (4 slices at a time, ~60 GB), 7.3 h for the tables, then the floats and the exact check (5 min). Pieces up to 11 digits, contexts up to 8:

| Layouts | μ (layouts) | ρ (pairs) | μ²/ρ (distinct) |
|:--|--:|--:|--:|
| pre length a multiple of 3 only | 9.495 | 9.518 | 9.472 |
| all pre lengths | 10.087 | 10.156 | 10.018 |
| all pre lengths, and U-only contexts before a nested y | **10.140** | 10.257 | **10.025** |

**The exact check passes** for the last row ([proof_b10_357/exact_11_8.txt](proof_b10_357/exact_11_8.txt)). It takes μ = 10.1353 (0.005 below the float) and t = 3.2047 (0.002 above √ρ). The layouts grow faster than 10.1353^n (`exceeds_one` at level 64, radius 1.00022). The pairs grow at most like t² = 10.2701^n (exact levels up to 349, the tail bounded by a super-solution). So μ/t = 3.16263 > √10 = 3.16228, and distinct values grow at least like **10.0022^n**. (The run's output says 10.0023: the script rounded to nearest. With μ/t = 3.16263 to five places, the square lies between 10.00225 and 10.00226, so 10.0022 is what is proved. Until 16 Nov 2026 these pages said 10.0023; the script now rounds down.) The counting lemma holds in base 10, and by Brand's argument A080035 has density 1 in base 10. The VM's log, the float growth rates and the 11-digit counts are in [proof_b10_357/](proof_b10_357/).

**A referee's report (8 Nov 2026, [referee_report_1.md](referee_report_1.md))** found three gaps and one restart hazard, none fatal. What we did about each (9 Nov):

- **Context hashes.** The context intersections CC and the x | U pairs BP grouped contexts by a 64-bit hash of (U, |Y|, sign). Different contexts can share a hash (the referee built two: (2, 0) and (3, 14321346784865822271)), and then pairs are lost and an x | U pair can be subtracted with the wrong U. We audited the run's own contexts (`python -m ptp.ctx_hash_audit`, [proof_b10_357/hash_audit_11_8.json](proof_b10_357/hash_audit_11_8.json), 10 min): 181,248,574 records, 34,789,661 distinct contexts, **no two distinct contexts share a hash**, and CC rebuilt with exact grouping equals the run's CC entry for entry (the set sizes match too, which ties the local context files to the VM's). So the run's tables are exactly what exact grouping gives. The code now groups by the whole context (the hash only picks a bucket), and repeated fingerprint keys count with their multiplicity, so the intersections are upper bounds whatever the data (tests in `tests/test_ctx.py`, including the referee's pair). Rerun on the 6 Nov data (10-digit pieces, 8-digit contexts, 1.4 h), the new builder gives tables identical to the old ones.
- **Nested y as long as E.** The operators let y have as many levels as E, which the written decoding lemma didn't cover. The level bounds above ("Nested y with as many levels as E") do; the counted family and the numbers stay the same.
- **The infix's digit budget.** The formula used k twice, and with s = 357 the constants would eat too much of m. With S = 357357 the rate needed becomes λ^((S − 2)/S) > 10, and 10.0022 gives 10.0021 ("The digit budget", above).
- **Restarts.** The x | U pairs were saved in two files (sum and progress), so a crash between the two writes could add a bucket twice on restart. They are now saved together in one atomic write. The run's tables were built in one go, with no restart (log), so it wasn't affected.

The referee also reran the small certificate (9.15), checked the operators against a direct enumeration for small pieces and contexts (no pair missing), and found the exact check's rational inequalities and tail bound sound. What remains for an outside check is to rerun `ctx_exact` on the 11/8 tables (750 MB, SHA-256 in the audit file); we reran it locally and got the same output.

**A brute-force check of the operators (9 Nov 2026).** The referee's enumeration covered pieces and contexts of up to 2 digits, one layer at a time. `ptp/ctx_bruteforce.py` checks the whole recursion against the definition (check 1 of [review_b10.md](review_b10.md)). On small exact tables it lists every layout of an n-digit run of `357…` from each start phase, by the rules: level 1, slotted level 1, contexts of all three pre-length classes, combos, U-only contexts, and nested y with as many levels as E. It groups the layouts by chain (x, E, U, Y at every level; by Step 4 of the review that is grouping by value), and counts layouts and ordered pairs with equal chains, per level, start and end phases and lengths. It compares these counts with the coefficients of the series built by the proof's own code: `single_parts` and the level recursion of `verify_single` for layouts, and `pair_bound`'s terms (every x | U correction included), the level 1 of `pair_parts` and the recursion of `_levels_then_tail` for pairs. For the comparison, z and s are set to truncated power series. The pair weights now go through `ctx_ops.pair_weight`. With one s it is s^(a+b), as before (the scalar output is unchanged, checked against the old code). With two variables it keeps the two layouts' lengths apart, so pairs are compared for every pair of lengths (a, b), not just by a + b. The tables are built three ways from the same sets: from plain Python sets, with ctx_tables' compiled helpers, and by `ctx_tables_big` itself (the builder of the 11/8 run). All three agree.

| Tables | Layouts up to | Layouts | Levels | Pairs, brute force | Pairs, operator |
|:--|--:|--:|--:|--:|--:|
| `357`, pieces ≤ 5 digits, contexts ≤ 4 | 12 digits | 3,875,189 | 11 | 5,146,299 | 5,149,947 |
| `357`, pieces ≤ 4 digits, contexts ≤ 3 | 14 | 9,458,486 | 13 | 11,164,956 | 11,170,046 |
| random, pieces ≤ 4 digits, contexts ≤ 3 | 13 | 889,402 | 8 | 1,355,596 | 1,355,678 |
| 39 more random tables (pieces ≤ 3, contexts ≤ 2) | 7–10 | up to 3.8 million | up to 8 | | |

The `357` tables are the exact value sets (cap 64) and contexts, thinned by a hash of the value so that a value is kept or dropped everywhere at once: piece values of at least 20 (resp. 8) kept at 1/1000 (1/100), contexts at 1/100 (1/50). The random tables draw x, u, y and contexts from small ranges, so values are shared across pieces, phases and context sets, and x | U happens far more often than in real data.

- **Layouts:** the operator equals the brute force on every entry, in every run.
- **Pairs:** the operator is never below the brute force on any entry. It is above by 0.006% to 0.13%.
- **The excess is fully explained.** The operator subtracts pairs whose x divides U when both layouts use the same kind of slot (two contexts, two combos, two U-only contexts, two u pieces). It doesn't subtract them across kinds: a context and a combo with the same (U, Y), or a U-only context and a u piece with the same U. There is no table for those. Neither layout of such a pair exists, so these pairs are extra, which is safe. When the brute force keeps those layouts as phantoms and also counts the phantom pairs whose slot kinds are crossed at every x | U node, it gives the operator's numbers on every entry, in every run. So the operator counts exactly the existing pairs plus these, and misses none. Subtracting them would need one more table (x | U for a context against a u piece). It could only lower ρ, by a small amount.
- **The check detects errors:** when the context–combo overlaps (CUY) or the x values shared between different pieces are left out of the tables, it reports undercounts; when the x | U counts of single layouts are left out, the layouts no longer match (`tests/test_ctx.py`).

What it doesn't cover: the real run's tables themselves (their values come from the fingerprint engine, tested on its own); fingerprint-only x, of which the toy tables have none (all values are exact); the decoding lemma, which is assumed (chains stand for values); and the exact rational arithmetic, which the referee found sound.

```bash
python -m ptp.ctx_bruteforce                      # rows 1 and 3, row 2 to 13 digits, random seed 1 (~2.5 min, 2 GB)
python -m ptp.ctx_bruteforce --real 4 3 14 --rate 0.01 --ctx-rate 0.02 --small 8 --max-chains 12000000   # 14 digits (~1.5 min, 6 GB)
python -m ptp.ctx_bruteforce --seeds 3-40 --no-big                                                         # random tables (~5 min)
```

```bash
python -m ptp.ctx_engine 10 357 7 contexts.npz                  # contexts up to 7 digits (~4 min)
python -m ptp.ctx_pieces 10 357 10 2 KEYDIR                      # pieces with their value keys (~1.6 h, 11 GB)
python -m ptp.ctx_tables KEYDIR 357 10 7 contexts.npz OUT         # intersections, saved per step (~1.3 h, < 7 GB)
python -m ptp.ctx_ops OUT/tables.pkl                              # mu, rho, mu^2/rho in floats
python -m ptp.ctx_exact OUT/tables.pkl 10                         # the exact check
# the proof: 8-digit contexts, 11-digit pieces, ~15 h on 8 vCPUs and 128 GB (every step resumes)
bash cloud/gcp_b10.sh      # ctx_engine 10 357 8 CTX stream; ctx_pieces 10 357 10; ctx_pieces_big 10 357 11 4 KEYDIR WORK 1.115e8;
                           # ctx_tables_big KEYDIR 357 11 8 CTX/below_8.npz CTX none OUT; ctx_ops; ctx_exact OUT/tables.pkl 10
```


**An independent check of the value sets (16 Nov 2026).** `ptp/orderly_check.py` is a second implementation of the value sets: plain Python with exact Fractions (the value sets are about 60 lines; the whole file, with its certificates and comments, about 340), written from the rules alone, sharing no code with the other modules, at any cap. Three results:

- **Base 5 by itself.** With pattern 234 and pieces of up to 6 digits it gives exactly the counts above, (1, 3, 14, 80, 663, 4433), (1, 3, 18, 89, 676, 4727), (0, 3, 15, 83, 576, 4762), and its own exact check of Brand's lemma passes (`python -m ptp.orderly_check 5 234 6`, 3 s). So density 1 in base 5 now rests on two unrelated programs, the second one short enough to read.
- **Bases 6, 7 and 8.** The same module rebuilds the nested slot encoding from its definition: the x, u, y and z tables, the pairs with x ∤ u (by trying every pair), the level map and its exact check (`--nested`). It passes at the same levels with the same radii as `orderly_base --cert`: base 6 (345) at level 2 with 2.909, base 7 (3456) at level 2 with 1.244, base 8 (357, 7-digit pieces) at level 7 with 0.810, 0.864, 0.907, 0.944, 0.978, 1.010 (4 min). So the counting behind bases 5 to 8 has been done twice. What both programs take from the write-up is the decoding lemma.
- **The compiled engine.** On 163 digit strings of up to 6 digits in bases 2 to 16, the sets of `orderly_engine` (cap 64) are equal to its sets, value for value.
- **The fingerprint engine.** In base 9 at cap 4096, for every piece of 357357… of up to 6 digits, `orderly_big` has the same number of values (for example 74,964, 77,467 and 76,950 at 6 digits). Its counts of integers, x values and u values are equal or a little lower, as they should be: it counts only the integers it can certify (11,045 certified x values for the 6-digit piece from phase 0, where 11,321 integers are new and not perfect powers). At 7 digits (about 5 minutes per piece in plain Python) the exact sets have 872,042, 884,910 and 867,581 values and `orderly_big` has 872,038, 884,886 and 867,555: it misses 4, 24 and 26 values. The likely reason (not checked value by value) is that it applies the cap to upper bounds on the sizes, and so drops a few values that would just fit. Fewer values is the safe direction either way.

Also rerun on 16 Nov 2026, on another machine and Python version (Linux, Python 3.13): the certificates of bases 5 to 8 (the same radii), `--recheck` of the three saved base-9 certificates, and a fresh build of the 9-digit base-9 certificate, whose tables came out identical to [certificate_b9_357_9digits.json](certificate_b9_357_9digits.json). The base-10 tables weren't available there, so the base-10 exact check was not rerun.

## Why base 10 is hard: how many values can n digits make?

**An upper bound: 20^n.** Every value of an in-order expression is also the value of a "reduced" expression: sums and products flattened (`(a+b)+c = a+(b+c)`), minus and division written as signs and inverses, `(a^b)^c = a^(bc)`, `1/a^b = a^−b`, unary minus pushed out. Counting reduced expressions by digits (`formal_counts`) gives 1, 7, 71, 885, 12,369, … (up to sign), growing like **20.02^n** (`formal_growth`: the singular point of their generating functions). So no string of n digits makes more than about 20^n values. **In base 21 or more, Brand's count can never beat b^n**, which improves Brand's 28.

**What strings really make (base 10, 64-bit cap).** Random strings make about 9 times more values per extra digit: 640, 5,541 and 52,883 on average for 4, 5 and 6 digits ([plan.md](plan.md)). A falling share of those are integers (47%, 33%, 22%). The new radical-free values per piece grow about ×7 per digit at 6–7 digits.

So base 10 needs λ > 10, and we measure 5.85 with pieces up to 7 digits (Brand's towers) or about 7.6 with the slot encoding (above). There's room under the 20^n ceiling: if long strings made close to that many distinct values, the method would work in base 10 and the density would be 1. But nobody can list the values of 15-digit strings, and the cap hides the huge ones (towers like `9^9^9`) that make up most of the count. **Base 10 stayed open** this way; contexts and a second moment (above) settled it.

## Base 10: where Brand-type counting alone stalls

*An earlier analysis (6 Nov 2026), kept for its numbers; contexts and a second moment (above) later proved base 10.*

Base 10 needs a spectral radius above 1; the encodings above give 0.33 (pattern `357`, 6-digit pieces). What we tried next, and why none of it was enough:

**Richer encodings.** Two more shapes decode by the same arguments: a `+ y` part with as many levels as E (not only fewer), and towers `A^E` whose base A is itself an encoded value with a nonzero `+ y` part (such values aren't perfect powers of one another; the argument is a sketch, not written out). A float estimate for base 10 (`357`, 6-digit pieces): the counts per level shrink by ×0.32 with or without them, and the total mass at z = 1/10 stays near 0.05. Every recursive shape adds terms proportional to that total, so below the threshold it can't tip the balance. What decides is the linear part: how much one level gains from short pieces.

**Longer pieces.** The growth per digit of the slot encoding (base 10, `357`, cap 64) is 5.88, 6.64, 7.15, 7.50, 7.73 for pieces up to 3 to 7 digits. The steps shrink by about a third each time, so it heads for about 8.2. That's below 9 as well, so base 9 at cap 64 may stall too.

**Larger caps.** Growth with 6-digit pieces: 7.57, 7.68, 7.74, 7.83 at caps of 64, 128, 256, 1024 bits (estimated without the x ∤ u correction). The `+ y` part doesn't need the cap at all: the decoding lemma needs |y| small only next to x^E, and Matveev's heights involve only x, x′ and u/u′. So y may be any integer a piece makes, up to about 2^(2^60), once every level above the first has E ≥ 2^73. The nonzero integers of `35735…` grow from 3,782 to 31,096 to 264,211 for 5, 6, 7 digits at a 4096-bit cap: ×8.2 and ×8.5 per digit.

**The deciding number: how many integers L digits make.** All values (fractions included) already grow about ×11 per digit at 7 digits, but only integers can be used (k is a position). The formal count of division-free expressions (`formal_counts(n, division_free=True)`: + − × and positive exponents, so integer values only) is 5, 35, 301, 2,911, 30,245, 329,647 for 2 to 7 digits and grows like **13.9^n** (`formal_growth(division_free=True)`). The real integer counts of `35735…` are 65%, 51%, 40% of it at 5, 6, 7 digits, a share falling by about ×0.78 per digit. If that held, real integer growth would head for about 13.9 × 0.78 ≈ 10.9: just above 10, too close to call.

**Why that doesn't settle it either way.** If the integer growth is above 10, the y slot's contribution Σ_L Y(L)/10^L diverges and the lemma holds for long enough pieces. But at 7 digits Y(L)/10^L is about 0.026, and at ×(10.9/10) per digit it would take some 40 more digits to reach 1, far beyond any computer. If the integer growth is below 10, this route can't work at all.

So base 10 looked out of reach of Brand-type counting with the tools of the time. What we thought would settle it:
- a theorem that n digits in a row (of some repeating pattern) make at least c·λ^n distinct integers with λ > 10: with the slot encoding, that alone proves density 1, no computation needed;
- a way to decode sums of towers of comparable size (where most of the 20^n formal count lives), which leads into S-unit equations with growing exponents;
- or a different construction from Brand's.

## What the data says, in each base

The share of D-digit numbers that are terms (`python -m ptp.orderly_base --shares B --digits …`). Base 10 is from the complete list; in other bases the 64-bit cap makes these lower bounds.

| Digits | Base 2 | Base 3 | Base 4 | Base 5 | Base 10 |
|--:|--:|--:|--:|--:|--:|
| 3 | 0 | 0 | 2.1% (1) | 1.0% (1) | 0.33% (3) |
| 4 | 0 | 1.9% (1) | 0.52% (1) | 0.80% (4) | 0.12% (11) |
| 5 | 6.3% (1) | 1.9% (3) | 1.4% (11) | 0.60% (15) | 0.10% (93) |
| 6 | 3.1% (1) | 2.1% (10) | 1.6% (50) | 0.69% (86) | 0.060% (541) |
| 7 | 4.7% (3) | 3.2% (46) | 1.7% (204) | | 0.041% (3,706) |
| 8 | 15% (19) | 4.2% (184) | | | |
| 9 | 7.4% (19) | | | | |
| 10 | 10.4% (53) | | | | |
| 11 | 11.2% (115) | | | | |

Run times on one core: base 2 at 11 digits 22 min, base 3 at 8 digits 32 min, base 4 at 7 digits 64 min (with other jobs running).

In bases 2, 3 and 4 the share rises (base 2 with an even/odd see-saw); in base 5 it falls and then wobbles; in base 10 it falls. None of this tells where the limit is. In bases 2 to 8 it is proved to be 1, and the numbers responsible are far beyond any table.

## A model for the visible range

The random-digits model of [THEORY.md](../../docs/THEORY.md), applied to expressions: a D-digit N is a term about as often as a random D-digit string makes a value inside the D-digit range, divided by the size of that range. We measured it by listing every value of random strings (`ob.values`, 64-bit cap):

| Digits | Values a random string makes in its own range (mean) | Predicted share | Found |
|--:|--:|--:|--:|
| 3 | 3.2 | 0.35% | 0.33% (3) |
| 4 | 13.0 | 0.14% | 0.12% (11) |
| 5 | 85 | 0.094% | 0.103% (93) |
| 6 | 478 | 0.053% | 0.060% (541) |

The model matches the falling share. It falls because the values a string makes inside its own range grow about ×4 to ×6.5 per digit, less than the ×10 the range grows. If that growth ever passed 10, the share would start rising. The 20^n reduced expressions leave room for it, but most of their values land far outside the number's own range.

## Constructions: can we make many N terms directly?

A direct way to a positive share would be a **suffix**: a digit string s such that every number ending in s is a term. Owen and Reid found such suffixes for the Friedman numbers (any order): `x.12588304 = x × 10^8 + 35482`. With the digits in order, s must split as s1.s2, where s1 makes 10^len(s) and s2 makes s's own value:

`x . s1 . s2 = x × (s1 → 10^L) + (s2 → s)`

Then A080035 would have lower density at least 10^−len(s): it can't have density 0.

What we searched (exact, 64-bit cap):

- every s = s1.s2 with both pieces up to 4 digits (s up to 8 digits; s1 may start with 0): **none** (3 min);
- s1 one of the 12 three-digit strings that make 10^8 (`108`, `198`, `258`, `288`, `378`, `468`, `528`, `558`, `648`, `738`, `828`, `918`; for example `258` is (2 × 5)^8), with every 5-digit s2: **none** (1.2 million tests, about 4.5 CPU-hours).

```bash
python -m ptp.orderly_base --suffixes 3 5    # the second search (checkpointed per prefix)
```

The trouble is that s2 has to make a number longer than itself that ends in its own digits. The odds per string are small (we'd guessed a few hits in 1.2 million and found none), and every extra digit of s multiplies the work by 10. So a suffix, if one exists, is probably longer than 8 digits. (It would have shown that A080035 doesn't have density 0 in base 10; density 1 is now proved, so that question is settled.)

## Still open

- **Bases 11 to 20**: is the density 1? Base 10 needed contexts, a second moment, 11-digit pieces and a 128 GB machine to pass by 0.0022; base 11 needs distinct values to grow faster than 11^n, about 1 more per digit.
- **Base 10, a second opinion**: the margin is thin and the proof rests on the context engine, the out-of-core pieces and the pair tables. One referee has read it (report 1, its gaps closed), and a brute-force enumeration confirms the operators at small sizes (above). Still to do: the list below.
- **Before sharing or writing a paper** (as of 9 Nov 2026; the publishing plan, venue, AI policies and arXiv endorsement are in [paper_plan.md](paper_plan.md)):
  1. A second referee pass: skipped (the fixes are documented, and the paper will be refereed anyway). Whoever reviews it can rerun `ctx_exact` on the 11/8 tables (`tables.pkl.gz`, 36 MB; SHA-256 of `tables.pkl` in [proof_b10_357/hash_audit_11_8.json](proof_b10_357/hash_audit_11_8.json)).
  2. Prior work: a literature check ([literature.md](literature.md)) found no density result for orderly Friedman numbers in any base from 5 to 20 since Brand (2013, 2017), and no bound like 20.02^n. Not yet seen: Gupta's 2025 Springer chapter (a survey). Michael Brand replied (9 Nov 2026): he won't co-author (it's our result, and he has moved to other topics) but would like to see the proof when it's ready. Erich Friedman is retired.
  3. Widen the margin (deferred, optional): contexts past 64 bits, roughly +0.045 to +0.08 by an extrapolation (not measured). No new mathematics: the decoding lemma already allows U up to 4096 bits. Work: the context engine past 64-bit integers (wider integers or fingerprints, as for pieces); the exact grouping, the CUY membership and the x | U check for bigger U (factoring is 64-bit only, so bigger U take the worst-case bound `_agg_bad` already uses for fingerprint-only values); tests. Then one more run on a 128 GB machine (~15 h, ~$6), which must rebuild the 11-digit pieces (the VM is deleted; only pieces up to 10 digits are saved locally).
  4. Write it up self-contained (a reading draft written by Claude is in [paper/](paper/README.md); the author rewrites it for submission): the grammar of the layouts, the decoding lemma with the level bounds, the second-moment lemma, why the pair operator counts every colliding pair (the brute-force check is evidence, not proof; a written definition of the family and proofs for both operators are now in [operators.md](operators.md), 16 Nov 2026, to be checked), the infix's digit budget, and the computations with how to reproduce them. Bases 5–10 and the base-21 bound fit in one paper.
  5. Archive the data on Zenodo (a DOI to cite; GitHub isn't meant for this) before submitting, so referees can use it: `tables.pkl.gz` (36 MB, enough to rerun the exact check), the 8-digit contexts (4.2 GB) and piece keys up to 10 digits (~7 GB) to rebuild the tables (both on the home PC, gitignored: `data/checkpoints/ctx357_m8/` and `data/checkpoints/orderly_big_keys/keys_b10_357/`), the checksums, and a git tag of the code.
  6. An OEIS comment on A080035's density, once the paper is out.
- Without unary minus, or without joining ([A386936](https://oeis.org/A386936)): not studied. The lemma's counts would change and would need rerunning.
