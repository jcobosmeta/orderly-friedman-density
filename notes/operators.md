# A080035 base 10: the counted family and its two operators

A self-contained definition of what the base-10 proof counts, and proofs that the layout operator never counts too many layouts and the pair operator never counts too few colliding pairs. This is the part [the paper draft](../paper/a080035_density.tex) leaves as a summary (its Appendix B), and item 4 of "Still open" in [density.md](density.md).

Written on 16 Nov 2026 by a review session (Claude), from the code: `friedman/ctx_ops.py` (the operators), `friedman/ctx_tables.py` (the tables), `friedman/ctx_exact.py` (the exact check), `friedman/ctx_engine.py` (contexts). Like the paper draft it is a reading draft, and it has been checked by us only. The brute-force comparison (`friedman/ctx_bruteforce.py`) tests the same statements on small tables; this page says why they hold.

## Short answer

- The family F is a set of expressions on runs of `357357…`, described by a grammar with five kinds of level (section 2).
- **Lemma L** (section 4): the coefficient of z^n in the layout series is at most the number of layouts of n digits in F.
- **Lemma P** (section 5): the coefficient of s^(a+b) in the pair series is at least the number of ordered pairs of layouts in F, of a and b digits, with equal values.
- Both lemmas use the decoding theorem (equal values have equal chains) and nothing else from number theory.
- With the exact check's two inequalities this gives distinct values ≥ c·10.0022^n for infinitely many n (section 6).

## 1. Pieces, contexts and the tables

**Pieces.** P = 3. The piece (g, L) is the string of L digits of `357357…` starting at phase g (0 at a 3, 1 at a 5, 2 at a 7), 1 ≤ L ≤ ML = 11. A piece that starts at phase g ends at phase g + L (phases are taken modulo 3 throughout). A value of a piece is a value its digits make with A080035's rules, every intermediate below 2^4096.

For each piece p the run fixes five finite sets of positive integers, each a set of values of p:

| Set | Members | Count in the tables |
|:--|:--|:--|
| X(p) | integers ≥ 2 certified not to be perfect powers | `cnt['x'][p]` |
| U(p) | integers ≥ 2 | `cnt['u'][p]` |
| Y(p) | positive integers; a y value is ±v with v in Y(p) | `cnt['y'][p]` = 2·\|Y(p)\| |
| ZA(p) | integers z with 4097 ≤ z < 2^63 | `cnt['zbig'][p]` |
| ZB(p) | integers z with 2^78 ≤ z < 2^4000 | `cnt['zslot'][p]` |

Which values of p are in each set (only values new for the phase, only integers the engine can certify) doesn't matter below. What matters: every member is a value of p, the sets are fixed, and X's members are not perfect powers.

**Contexts.** A context is a pair of integers (U, Y) with U ≥ 1 and (U, Y) ≠ (1, 0), standing for the map T ↦ U·T + Y. It is made by a pre part (digits just before a tower) and a post part (digits just after it), as in the paper's definition. A context class is c = (h, r, g, m): the pre part starts at phase h and has length p ≡ r (mod 3); the post part starts at phase g; the total length is m, 1 ≤ m ≤ MC = 8. So the post part ends at phase g + m − r. C(c) is a fixed set of contexts made by such digits, with |U|, |Y| < 2^64. C0(c) is the subset with Y = 0 (the **U-only** contexts).

The identity (1, 0) is left out on purpose: "no context" is a separate option below.

**Tables.** All are nonnegative integers.

| Table | Meaning | Direction |
|:--|:--|:--|
| W(p, q) | pairs (x, u) in X(p) × U(q) with x ∤ u | at most the true number |
| BAD(p, c) | pairs (x, κ) in X(p) × C(c) with x \| U(κ) | at least the true number |
| I_x(p, q), I_u, I_y, I_za, I_zb | \|X(p) ∩ X(q)\|, and the same for U, Y, ZA, ZB | at least |
| CC(c, c′) | \|C(c) ∩ C(c′)\| (also for the U-only sets) | exact (the 11/8 run grouped contexts by a hash, which the audit showed to be one-to-one on them; the code now compares them exactly) |
| CUY(c, q, q′) | contexts (U, Y) in C(c) with U in U(q) and \|Y\| in Y(q′); q = none means U = 1, q′ = none means Y = 0 | at least |
| BP(p, p′, c, c′) | pairs (x, κ) with x known exactly, x in X(p) ∩ X(p′), κ in C(c) ∩ C(c′), x \| U(κ) | at most |
| BPu(p, p′, q, q′) | pairs (x, u), both known exactly, x in X(p) ∩ X(p′), u in U(q) ∩ U(q′), x \| u | at most |

"At least" tables come from fingerprint keys (two values with one key count as equal). "At most" tables count only what is known exactly. W and BAD take the worst case for values known only by fingerprint.

## 2. The family F

A **layout** is a run of digits of `357357…` with a way to read it. Layouts have a **level** h ≥ 1, a start phase and an end phase, and a positive integer value. Throughout, "x from p" means a member of X(p), and so on.

**Level 1, slot-free.** `x | z`: x from a piece p, then z from ZA(q), where q starts where p ends. Value x^z.

**Level h, general form.** `[pre] | x | E | [post…]` with value U·x^E + Y:

- E is the **exponent part**: for h ≥ 2 a layout of level h − 1; for h = 1 (a **slotted** level-1 layout) a member of ZB(q) for a piece q.
- x is from a piece p of length L1, placed right before E.
- The rest decides U and Y, in one of five ways (the **kind** of the level):

| Kind | Digits around `x \| E` | (U, Y) | Condition | Levels |
|:--|:--|:--|:--|:--|
| I (identity) | none | (1, 0) | | all |
| C (context) | a pre part before x and a post part after E, of class c | a context in C(c) | x ∤ U | all |
| B (combo) | after E: a u piece q (or none), then a y piece q′ (or none), of total length > MC | (u, ±v), u in U(q) or 1, v in Y(q′) or Y = 0 | x ∤ u | all |
| Nu (nested, u piece) | after E: a u piece q (or none), then a layout λ of level ≤ h − 1 | (u, ±value(λ)) | x ∤ u | h ≥ 2 |
| N0 (nested, U-only) | a pre part and a post part of class c making a U-only context, then a layout λ of level ≤ h − 1 | (U, ±value(λ)) | x ∤ U | h ≥ 2 |

In kinds I, B and Nu the level starts at x (no pre part, r = 0). In kinds C and N0 it starts at the pre part: if the level starts at phase h0 and the pre part has length ≡ r, then x starts at phase h0 + r.

Two layouts are **the same layout** when they have the same level, kind, cut points and classes, and the same members at each place (the same x, z, context, u, v, sign, and recursively the same E and λ). F is the set of all layouts. Each is an expression on its digits in order with A080035's operations: a context is built around x^E step by step, and the nested forms add or subtract a bracketed λ.

**The same value can have several layouts.** For example a u piece of at most 8 digits after E (kind Nu) and the U-only context those same digits make (kind N0) give two layouts with one value. F keeps both. That is allowed: the second-moment lemma is about any finite family with repeats, as long as the pair count includes every pair, these included.

## 3. Values and chains

By the level bounds (paper, the lemma "level bounds"), level-h values lie in [a_h, b_h] with b_h < a_(h+1), slot-free and slotted level-1 values don't overlap, and every piece or context value is below 2^4096 < a_1.

The **chain** of a layout is: its level; for a slot-free level-1 layout, (x, z); otherwise (x, U, Y) and the chain of E (for a slotted level 1, the integer z in place of it), where Y is an integer if |Y| < 2^4096 and otherwise a sign with the chain of λ.

**Decoding theorem** (paper, "decoding with levels" in Appendix A). Two layouts of F with equal values have equal chains.

It needs x not a perfect power, U ≥ 1, x ∤ U, and the size bounds. All five kinds satisfy them: U is 1, a u value or a context's U, and the condition column of the table is exactly x ∤ U.

**The converse is trivial:** equal chains give equal values. So "equal values" and "equal chains" are the same relation on F, and the pair count can be done on chains.

## 4. The layout operator

G_h(z) is the 3 × 3 matrix whose (i, j) entry is the series Σ z^(length) over the level-h layouts from phase i to phase j, as computed by `single_parts` and the recursion in `verify_single`.

The code builds, for each start phase h0, class r and x-piece length L1 (so p = (h0 + r, L1)), a matrix M[g][e] for "everything around E except E itself", where E ends at phase g and the level ends at phase e:

- kind I (r = 0): |X(p)|·z^L1 at e = g;
- kind C: (|X(p)|·|C(c)| − BAD(p, c))·z^(L1+m) at e = g + m − r, for each class c = (h0, r, g, m);
- kind B (r = 0): W(p, q)·cnt_y(q′)·z^(L1+L2+L3), with |X(p)| in place of W when there is no u piece and 1 in place of cnt_y when there is no y piece, for L2 + L3 > MC.

And for the nested kinds, a matrix to be multiplied by 2·(G_1 + … + G_(h−1)) (the 2 is the sign of Y):

- kind Nu (r = 0): |X(p)|·z^L1 (no u piece) and W(p, q)·z^(L1+L2);
- kind N0: (|X(p)|·|C0(c)| − BAD(p, c0))·z^(L1+m).

Level 1 is Σ |X(p)|·|ZA(q)|·z^(L1+L) plus, for each M, Σ |ZB(q)|·z^L·M. Level h ≥ 2 is G_(h−1), from the phase where x ends, times M plus the nested terms.

**Lemma L.** For every h, i, j and n, the coefficient of z^n in G_h[i][j] is at most the number of level-h layouts of n digits from phase i to phase j.

*Proof.* A layout is one choice at each place of the grammar, and the places are independent except for the conditions x ∤ U and x ∤ u. So the number of layouts with given cut points and classes is a product of set sizes, with the pairs (x, U) or (x, u) that fail the condition taken out. The code multiplies the same set sizes and takes out BAD (at least the failing pairs) or uses W (at most the passing pairs). Every other factor is an exact set size, and by induction the factor for E and for λ is at most the number of lower-level layouts. Different cut points, classes or kinds give different layouts by definition, so nothing is counted twice. Rounding down (`_floor`) only lowers the coefficients. ∎

Two details checked against the code:

- Kind B requires total length > MC in both operators. Shorter u and y pieces after E are contexts of class r = 0 already when their values fit a context's 64 bits; the few that don't are simply not in F. Either way the two operators agree on what F is, which is all the lemmas need.
- The slotted level 1 uses M only, not the nested kinds, in both operators.

## 5. The pair operator

The pair series has 9 states, a phase for each of the two layouts. PG_h(s) is the 9 × 9 matrix whose entry from (i, i′) to (j, j′) is meant to bound Σ s^(a+b) over ordered pairs (φ, φ′) of level-h layouts with equal values, φ from phase i to j with a digits and φ′ from i′ to j′ with b digits. It is computed by `pair_parts`, `bp_matrix`, `bpu_matrices` and the recursion in `_levels_then_tail`.

**Lemma P.** For every h, every four phases and every a, b, the coefficient of s^(a+b) in PG_h is at least the number of such pairs with lengths a and b. (With the two-variable weight of `pair_weight` the same holds for each (a, b) separately.)

*Proof.* By section 3 a pair has equal values exactly when it has equal chains. Induction on h.

*Level 1, slot-free against slot-free.* Equal chains mean x = x′ and z = z′. For x pieces p, p′ and z pieces q, q′ the number of pairs is |X(p) ∩ X(p′)|·|ZA(q) ∩ ZA(q′)| ≤ I_x(p, p′)·I_za(q, q′), which is the term in the code.

*Level 1, slot-free against slotted:* no pairs, their values don't overlap.

*Level h in the general form (slotted level 1 included).* Let φ and φ′ have equal chains. Then:

1. x = x′, a common member of X(p) and X(p′). The number of choices is at most I_x(p, p′). The code runs over all (h0, r, L1) and (h0′, r′, L1′), so over all pairs of x pieces at all pairs of positions.
2. The exponent parts have equal chains. For h ≥ 2 the number of such pairs is bounded by PG_(h−1) (induction), from the pair of phases where x and x′ end. For a slotted level 1 it is |ZB(q) ∩ ZB(q′)| ≤ I_zb(q, q′).
3. (U, Y) = (U′, Y′). This is where the kinds meet. Y is small (below 2^4096) in kinds I, C, B and at least a_1 in kinds Nu, N0, so a small kind never pairs with a nested kind. The two tables below list every remaining pair of kinds.

Small kinds, pairs with (U, Y) = (U′, Y′):

| | I | C (class c′) | B (pieces q′, q″) |
|:--|:--|:--|:--|
| **I** | 1 | 0: (1, 0) is not a context | 0: a combo has u ≥ 2 or Y ≠ 0 |
| **C (class c)** | 0 | \|C(c) ∩ C(c′)\| = CC(c, c′) | contexts of C(c) equal to a combo: ≤ CUY(c, q′, q″) |
| **B (pieces q, q̂)** | 0 | ≤ CUY(c′, q, q̂) | same shape only (a u piece in both or in neither, a y piece in both or in neither): ≤ I_u(q, q′)·2·I_y(q̂, q″), with 1 for a missing factor |

For B against B: if only one has a u piece, U = 1 ≠ U′; if only one has a y piece, Y = 0 ≠ Y′. With both, u = u′ is a common member of the two U sets, and Y = Y′ is a common member v of the two Y sets with a common sign, hence the 2. For C against B: the combo's (u, ±v) must equal the context; each context matches at most one combo, and it is counted by CUY when its U is in U(q′) (or is 1 when there is no u piece) and its |Y| is in Y(q″) (or Y = 0).

Nested kinds, pairs with U = U′ (Y is treated after the table):

| | Nu, no u piece | Nu, u piece q′ | N0 (class c′) |
|:--|:--|:--|:--|
| **Nu, no u piece** | 1 | 0: u′ ≥ 2 | 0: a U-only context has U ≥ 2 |
| **Nu, u piece q** | 0 | ≤ I_u(q, q′) | ≤ CUY(c0′, q, none) |
| **N0 (class c)** | 0 | ≤ CUY(c0, q′, none) | \|C0(c) ∩ C0(c′)\| = CC(c0, c0′) |

A U-only context has Y = 0 and is not the identity, so its U is at least 2; that gives the zeros. For the nested kinds, Y = Y′ means equal signs (2 choices) and λ, λ′ with equal chains, of a common level k ≤ h − 1; the number of such pairs is bounded by PG_k (induction), and the code multiplies by 2·(PG_1 + … + PG_(h−1)).

Every entry of both tables is a term of `pair_parts`: `Rctx` holds the first table (identity, CC, the combo pairs, CUY in both orders), `Nn` and `N0pair` the second. The lengths and phases follow the same bookkeeping as in the layout operator, once for each layout. So before the corrections, the coefficient is at least the number of pairs of *all* readings, including those that fail x ∤ U.

*The corrections.* The code subtracts, per pair of x pieces:

- BP: pairs (x, κ) with x exact, in both x sets, κ in both context sets, x | U(κ) (kind C against C, and N0 against N0 with the U-only sets);
- BPu: pairs (x, u), both exact, x in both x sets, u in both u sets, x | u (kind B against B of the same shape, times the y factor; kind Nu against Nu).

Each subtracted item is a pair of readings with the same x and the same U, where x | U. Neither reading is a layout of F (both fail the condition), so no pair of F is removed. Each is subtracted once, from the term that counted it: a pair of readings determines its kinds, classes and pieces. Pairs of failing readings of *different* kinds (C against B, N0 against Nu) are not subtracted, and pairs involving values known only by fingerprint are not subtracted; both stay in the count, which only raises it. Rounding up (`_ceil`) only raises it too. ∎

**Consistency with Lemma L.** A reading that fails x ∤ U is in neither count's target: Lemma L takes out at least all of them, Lemma P leaves in at most some of their pairs. That is the safe direction on both sides.

## 6. What the exact check then gives

Let L_n be the number of layouts of n digits in F (all levels, all phases) and Π_n the number of ordered pairs of them with equal values.

- `verify_single` finds a level h and a positive vector v with A_h·v > v at z = 1/μ, with G_(h−1) positive in every entry. The level map only grows with h (its nested term is a growing sum), so the G_h grow without bound at z = 1/μ. By Lemma L, Σ_n L_n·μ^(−n) diverges, so L_n > (μ − ε)^n for infinitely many n.
- `pair_bound` computes PG_1 … PG_H exactly, rounded up, and checks a matrix X with X ≥ 𝓛_(Q+X)(g + X), where Q bounds PG_1 + … + PG_H and g bounds PG_H. If a partial tail PG_(H+1) + … + PG_(H+k) is at most X, so is the next: the level map is linear in its exponent input and monotone in its nested sum, and every coefficient is nonnegative (the code asserts it after the corrections). So Σ_h PG_h converges at s = 1/t, and by Lemma P, Π_n·t^(−2n) ≤ C for every n.
- Second moment: the distinct values among the layouts of n digits number at least L_n²/Π_n ≥ (μ − ε)^(2n)/(C·t^(2n)) for infinitely many n. With μ = 10.1353 and t = 3.2047, (μ/t)² > 10.0022.

All values are positive integers made by n digits of `357357…`, so this is the hypothesis of the reduction (paper, "reduction to counting").

## 7. What this page does not prove

- That the tables are what section 1 says, in the stated directions. That is the code of `ctx_tables.py`, `ctx_tables_big.py`, `orderly_big.py` and `ctx_engine.py`, covered by their tests, the hash audit and the brute-force check.
- The decoding theorem and the level bounds (paper, Appendix A).
- The exact arithmetic of the final run (rerun `python -m friedman.ctx_exact data/proof_b10_357/tables.npz 10` from `code/`).

## 8. For the paper

Sections 2 to 5 can replace the summary in Appendix B. Three things to carry over that the draft doesn't say:

1. The identity is not a context, and U-only contexts therefore have U ≥ 2 (used twice in the tables above).
2. F may contain two layouts with one value (a short u piece and the U-only context of the same digits). Say so, and say that the second-moment lemma allows it.
3. Small and nested kinds can't collide because of the size of Y. This is the level bound for single pieces (below 2^4096 < a_1), and it is what keeps the two tables apart.
