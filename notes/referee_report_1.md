# Adversarial referee report: A080035 in base 10

**Date:** 8 November 2026  
**Reviewed:** `a080035_b10_review.zip`  
**Input SHA-256:** `d3ae7641cb495cfcd9ea4b3c5406a0577081295dc72974f2700329a7faa2cdba`

## Recommendation

**Do not yet regard this package as a verified proof of density 1.** I found a reproducible defect in the claimed one-sided safety of the context-hash collision tables, an actual counted layout outside the stated nested-term decoding hypotheses, and an omitted digit-overhead issue in the reduction to infixes.

The latter two have repairs described below. The hash defect must be resolved against the actual eight-digit context data, or by rebuilding the affected tables with an exact equality check. I have **not** found a counterexample to the density theorem, nor established that a hash collision occurs in the supplied run. The distinction matters: a counterexample to a purportedly safe routine invalidates its general safety argument, but does not by itself show that this particular numerical result is wrong.

The ZIP omits the large `tables.pkl` file used by the final exact check. Accordingly, I could inspect its algorithm and reproduce smaller checks, but could not independently verify the reported 11/8 certificate or its 10.0023 growth rate.

## Step-by-step verdict

| Step | Verdict | Reason |
|---|---|---|
| 1. Infix construction | **Gap, fixable** | The displayed formula uses k twice, and fixed `s=357` requires a digit-overhead estimate. A factored formula and `s=357357` repair this, conditional on the counting bound. |
| 2. Positions and density | **Sound, conditional on Step 1** | A separated subset of positions gives independent digit windows; subsequential exponential growth suffices. The argument extends to all integer cutoffs, not only powers of ten. |
| 3. Legal layouts | **Sound in the examined construction** | Integer affine contexts, shifted phases, division, and U-only contexts preserve digit order. There is a specification mismatch about permitted nested heights, addressed under Step 4. No claim of exhaustive validation of all 11-digit piece records. |
| 4. Decoding | **Gap, fixable** | The code admits same-level E and Y, contrary to the principal proof's hypothesis. A nine-digit witness violates `abs(Y)<E`. Wider level-range bounds appear to repair the actual family; details below. |
| 5. Second moment | **Gap, fixable in implementation; actual-run impact unresolved** | Hash intersections can undercount, and hash-based BAD-pair subtraction can remove an existing valid diagonal pair. Small exact phase/operator checks found no additional missing structural terms. |
| 6. Exact check | **Sound conditional mechanism; final instance unverified** | The rational inequalities and tail induction are sound on valid inputs. Missing tables prevent a final-instance rerun; exact arithmetic cannot repair unsound collision-table inputs. |

No gap identified here is proved fatal to the underlying theorem. “Fixable” does not assert that a changed numerical certificate will still clear 10.

## Finding 1: context hashing is not one-sided safe

**Locations:** `friedman/ctx_tables.py:28,67,95,120,305`; `friedman/ctx_tables_big.py:37,51,77,101`.

Context sets retain distinct exact `(U,Y)` maps. They are subsequently reduced to 64-bit hashes for intersection counting. `_cooc` and `_cooc_acc` count each set ID only once in a hash group. If two different maps in a set have the same hash, the diagonal is smaller than the number of maps. Thus the assertion that these intersections can only be too large is false.

This is not merely an abstract pigeonhole objection. The bundled `audit/hash_check.py` constructs these exact bounded contexts:

- A = `(U,Y) = (2,0)`;
- B = `(U,Y) = (3,14321346784865822271)`.

Both are within the stated 64-bit bounds. The package's actual hash function sends both to:

```
12988525736304065701
```

For the set `{A,B}`, the true self-intersection is 2; the routine returns 1.

### The subtraction can be worse than the raw intersection

`_badpair` and `_badpair_acc` use `u = us[i]`, the first U in the entire hash group, then apply its divisibility to every set ID appearing in that group. Hash equality does not establish equality of U.

Take an x-piece containing just x=2, and two context sets `{A}` and `{B}`, with A's record first. For the B/B diagonal:

- x does not divide U(B)=3;
- there is one valid diagonal pair;
- the hash-based intersection returns 1;
- the BAD-pair routine nevertheless subtracts 1, using U(A)=2;
- the corrected pair contribution is 0.

The same failure reproduces with the out-of-core accumulation routines actually used by the 11/8 run. Nonnegativity assertions do not detect it: the incorrect answer is zero, not negative.

**Scope of the counterexample:** these are synthetic inputs satisfying the numerical bounds, not contexts shown to be constructible from the actual eight-digit periodic substrings. The actual run remains unresolved. The finding disproves the stated deterministic justification, rather than proving an actual collision in that run.

### Required repair

Either:

1. Verify globally, over every context record used by the final run, that each hash identifies one exact `(U,Y)` map; or
2. Retain exact `(U,abs(Y),sign(Y))` keys in each bucket and group by those exact keys for both CC and BP.

Checking only `CC[c,c] == C[c]` is insufficient for the divisibility subtraction: two different singleton sets can collide while both diagonals are initially correct. Global equality within hash groups, or exact grouping, addresses both failures.

Simply omitting BP would be conservative but could cost the numerical margin. Likewise, changing the raw intersection count to an overestimate does not alone justify a subtraction based on the wrong U.

For the independently rebuilt five-digit context data, I checked global hash injectivity: **53,647 distinct maps and 234,426 repeated records; no unequal maps shared a hash**. This certifies that specific smaller context dataset against this objection, not the eight-digit dataset.

## Finding 2: an actual counted nested term violates the decoding hypothesis

**Locations:** `density.md:120,155,187,303`; `review_b10.md`, Step 4; `friedman/ctx_exact.py:39,191`; the corresponding recurrences in `ctx_ops.py`.

At outer level h, the single operator adds `G[h-1]` to the nested-Y sum before using it. The pair recurrence does the same explicitly. Thus Y may have the **same** level as E. The principal decoding argument instead assumes fewer levels and concludes `abs(Y)<E`. A later exploratory note acknowledges the richer shape, but does not supply the required argument for the certified recurrence.

Here is an actual example within the current 4096-bit piece rules, using just `357357357` in order:

```
3^(5^(73^5)) + 7^(3^57)
```

At the outer level, x=3 and U=1, while

```
E = 5^(73^5),     Y = 7^(3^57).
```

The digit blocks are `3 | 5735 | 7357`.

E is a slot-free level-1 value: its exponent `73^5 = 2073071593` is made by the piece `735` and lies between 4097 and 2^63. Y is a slotted-family level-1 value with identity context: its exponent `3^57 = 1570042899082081611640534563` is made by `357`, lies above the implemented slot threshold 2^78, and lies below 2^4000. The code contains and certifies both exponent records. They are new at their respective starting phases and lengths.

Yet Y>E, since 7>5 and 3^57>73^5. Numerically, their base-2 logarithms are approximately 4.408e27 and 4.814e9, respectively. Therefore the stated `abs(Y)<E` bound cannot justify the family actually counted.

This is **not** a collision between different chains. It identifies a false hypothesis in the proof of collision completeness.

### A repair retaining the counted family

Use global intervals for the actual levels, allowing negative Y and both level-1 subfamilies. Let

```
a_1 = 2^4097,
b_1 = 2^(2^4013),
a_(h+1) = 2^(a_h-1),
b_(h+1) = 2^(4096 b_h + 4098).
```

They safely contain the implemented values when piece bases and multipliers are below 2^4096, and nested Y has any level at most h. The initial upper bound includes the multiplier and additive piece in the slotted family; the initial lower bound also holds for its enormous exponents. All outputs are positive.

Inductively, one can maintain

```
b_h <= 2^(a_h/16).
```

Indeed this holds at h=1. It implies the next lower bound because `2^a_h - b_h > 2^(a_h-1)`, and the next upper-bound invariant because `4096 b_h + 4098 <= 2^(a_h-5)` for these enormous a_h. It also implies `b_h < a_(h+1)`, separating levels.

For two purportedly equal outer values at the same level h+1, E,E' >= a_h and abs(Y),abs(Y') <= b_h. If the products differ,

```
0 < abs(U' x'^E' / (U x^E) - 1)
  <= 2 b_h / 2^E
  <= 2^(1 - 15E/16).
```

The same equality, together with the small relative perturbations, gives `max(E,E') <= 4096 E + 4098`. Matveev with the original fixed height bounds contradicts this at E>=2^4097 with enormous room to spare. The product-vector argument then recovers x,E,U, and finally Y. The size intervals determine the level of a nested Y; induction recovers its chain.

The separate slotted level-1 case still uses the bounded-piece Matveev argument. I checked its actual threshold: the code chooses 2^78, not the brief's conservative 2^80. With the displayed standard constant, the decisive upper/lower-bound comparison has ratio approximately **1.0086330792** at 2^78. Thus I did not find a threshold failure there. A final proof should state the threshold actually used and justify it with explicit numerical bounds.

I checked Matveev's original Corollary 2.3: the real rational case is applicable without multiplicative independence. The coefficient `1.4*30^6*3^4.5` is safely larger than the corresponding `(e/2)*30^6*3^4.5` linear-form coefficient; converting a sufficiently small multiplicative perturbation to a logarithm costs only a factor 2. The principal problem here is the allowed Y range, not a missing independence assumption.

## Finding 3: infix overhead must be paid

The displayed expression

```
x*10^(len(m)+k) + m*10^k + y
```

uses k twice. One contiguous block of digits making k does not supply both occurrences. Factor it:

```
(x*10^len(m) + m)*10^k + y.
```

This resolves reuse of k, but the length constants still consume digits. Brand's construction pays for two copies of the repetition count r. With the brief's fixed `s=357`, the elementary construction leaves a fraction `(357-2)/357` for the variable block, up to a constant. The quoted per-digit rate 10.002267 then becomes approximately **9.87406** per full infix digit. Brand's additional restriction making k a multiple of the infix length consumes another copy and gives approximately **9.81057**. Neither clears 10.

This does not disprove the reduction: the spacing argument allows arbitrary k, and a longer repeated base block makes the loss negligible. But `growth > 10` is not by itself the advertised fixed-s argument.

### Explicit repair with `S=357357`

Set S=357357 and ell=6. Put r=S*r0 and m equal to r copies of S. The legal expression is

```
(x*10^(ell*r) + ((10^(ell*r)-1)/(10^ell-1))*S)*10^k
   + the individual leading zeros of the suffix + y.
```

All constant leaves occur between x and the suffix. They can be supplied successively by complete copies of S, in the written order. For example 1=S/S; 10 is ten such ones added; ell is six such ones added; and each occurrence of r is the sum of r0 literal copies of S. The two appearances of ell*r need separate digits, which are included in this count.

The constants other than the two r sums use

```
C = 4*20 + 3*12 + 2*2 + 1 = 121
```

copies of S. Thus the available block for k has

```
c_k = (S-2)*r0 - 121
```

copies, and the full infix has S*r0 copies. For numbers sufficiently long that the fixed window is internal, x is nonempty. Leading zeros in the suffix are used as separate `+0` terms; an all-zero suffix is handled entirely this way.

A subsequence of long periodic runs can be adjusted to the required lengths at bounded cost: prepend/append bounded positive digit strings as multiplicative factors to fix phases and end at a whole S block, then append identities `S/S` or `S^(S-S)` to reach an admissible c_k. These identities consume respectively two or three S blocks, so any sufficiently large padding length works. The needed padding is bounded independently of n because S is fixed and admissible c_k form an arithmetic progression. Each multiplication is injective on the original positive k values.

Consequently a verified rate lambda=10.002 on the unpadded runs gives a full-infix rate

```
lambda^((357357-2)/357357) > 10.00187 > 10.
```

This repairs the digit-overhead issue, conditional on the counting certificate. It does not require assuming that the new encoded values form Brand's original radical-free tuple prefix code.

## Step 2 details: overlap and limsup do not break the argument

For a fixed infix of length m with K distinct usable nonnegative offsets, greedily select offsets at least m apart. At least K/m remain. Their digit windows are disjoint, so the fraction of sufficiently long suffixes missing all selected windows is at most

```
(1-10^(-m))^(K/m) <= exp(-K/(m*10^m)).
```

Any exponential rate above 10 for K versus m makes this arbitrarily small. A subsequence of m is sufficient: for each epsilon choose one finite block and its finite offset set, then let the length of the ambient integer tend to infinity.

Fixing the block and offsets yields a condition on finitely many trailing digits. Its density exists over arbitrary cutoffs X, with a vanishing incomplete-residue-block error. Thus the conclusion is natural density 1, not merely density along X=10^D.

For the second moment, a finite pair series at s=1/t bounds every same-length coefficient by `C*t^(2n)`, even though it also counts unequal-length pairs. Combine this with a common subsequence of single-layout counts. If only `limsup >= mu` has been established, use any slightly smaller mu' with `(mu'/t)^2>10`; do not infer an endpoint bound `c*mu^n` from limsup alone. The advertised strict margin permits this choice.

## What passed in the operator and exact-arithmetic audit

I independently enumerated legal outer factors using exact small piece/context value sets, all three phases, pieces of at most two digits, and contexts of at most two digits. I grouped these factors by their numerical `(x,U,Y)` or `(x,U)` data and compared exact weighted pair counts at s=1/7 against the assembled operators.

Results:

- Both single operators match the direct enumeration exactly.
- Ordinary outer factors: 0 undercounted entries; 4 overcounted entries.
- Nested-Y prefixes: 0 undercounted entries; 113 overcounted entries.

The extra pairs are conservative, consistent with the incomplete subtraction of forbidden mixed forms. This test checks local operators and phase boundaries, not a complete length-15 grammar enumeration or the 11/8 tables.

All **59 supplied unit tests pass**, after installing the declared numba dependency. The tests do not themselves establish the final certificate.

I also rebuilt the six-digit-piece/five-digit-context instance from scratch and reran `friedman.ctx_exact` on it. The layout check passed at level 75 (mu approximately 9.2857); the pair check passed with t approximately 3.0697, 400 exact levels, and a successful rational tail bound. The resulting distinct-value growth bound is approximately **9.1502**, reproducing the package's smaller benchmark. The command correctly prints `not proved` when asked to beat base 10: this smaller rate is below 10. This validates the small computational instance, subject to the mathematical repairs above, and does not verify the omitted 11/8 input.

I found no flaw in the rational tail-super-solution argument, conditional on valid nonnegative pair terms. Write Q for an upper bound on the sum through H and g for the level-H bound. The code checks

```
X >= L_(Q+X)(g+X).
```

If a partial tail is <=X, monotonicity in the nested-Y sum and linearity in the exponent-level input give the next partial tail at most the displayed right-hand side. This inductively bounds the whole tail. Upward rounding makes this conservative.

Likewise, `A*v>v` with positive v and nonnegative A suffices; **strict positivity of every entry of A is not required**. The brief's suggestion that it is required is not a genuine objection. Floating eigensolvers and fixed-point iterations propose candidates; the acceptance inequalities use Fractions. The final ratio test is rational. Early float stopping may miss a proof, but does not manufacture a successful rational inequality.

## Additional checkpoint defect, not established to affect this run

`ctx_tables_big.py:473-474` saves the accumulated BP array and its progress index separately. A process interruption after the array is saved but before the index advances causes the last bucket to be added again on restart. BP is subtracted from the collision upper bound, so double accumulation can be unsafe. Save the pair `(BP,next_bucket)` atomically or save immutable bucket contributions.

The included log shows a restart earlier in the run, but a continuous displayed sequence of BP buckets 1 through 16. I found no evidence that this failure actually occurred in the reported certificate. It is a reproducibility defect in the advertised resume mechanism, not a claim of corrupted results.

## What is needed to close this review

1. Supply the actual 11/8 `tables.pkl`, or an equivalent verifiable exact certificate, so the final rational check can be rerun.
2. Supply or execute an exact global hash-equality audit over the eight-digit context data, or rebuild CC/BP by exact context equality. Archive the audit result and input hashes.
3. Replace the nested-term proof with a version covering the implemented same-level Y family, including positivity and level separation under subtraction.
4. State a valid infix reduction with its digit budget, for example the S=357357 repair above.
5. Make the checkpoint update atomic before relying on interrupted/restarted recomputations.

The present evidence supports continuing the proof effort. It does not support treating the existing `LEMMA PROVED` log line as a complete independent verification.

## Primary sources consulted

- Michael Brand, *On the density of nice Friedmans*, arXiv:1310.2390, especially the infix discussion and Lemma 1: https://arxiv.org/pdf/1310.2390
- Michael Brand, *On the density of Friedman numbers*, Parabola 53(1), 2017, Sections 4–6, especially the explicit digit-budget equations: https://www.parabola.unsw.edu.au/sites/default/files/2024-03/vol53_no1_1.pdf
- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izvestiya: Mathematics 64(6), 2000, 1217–1269, Corollary 2.3: https://doi.org/10.1070/IM2000v064n06ABEH000314

## Reproduction

Run the audit scripts from the root of the extracted original package, with numpy, mpmath and numba installed:

```
PYTHONPATH=. python audit/hash_check.py
NUMBA_NUM_THREADS=2 PYTHONPATH=. python audit/nested_check.py
PYTHONPATH=. python audit/operator_check.py
python -m unittest tests.test_ctx tests.test_orderly_base tests.test_orderly_engine tests.test_orderly_big
```

The accompanying archive contains this report, the scripts and their outputs, the supplied-test output, and the small-run logs. Original proof source files were not modified.
