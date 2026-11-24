/-
# Orderly Friedman numbers have density 1 in base 10 (given the counts)

The paper proves base 10 with *layouts* (nested towers with contexts, pieces of up to 11 digits)
and a *second moment*: if runs of `n` digits have many layouts and few pairs of layouts with the
same value, they have many distinct values. Its exact check shows, for the pattern `357…`:

* layouts: the layout counts grow faster than `10.1353^n` along a subsequence (their generating
  function diverges at `z = 1/10.1353`);
* pairs: the pairs of layouts with equal values number at most `C · 3.2047^(2n)` for every `n`
  (the pair generating function converges at `s = 1/3.2047`, total at most `0.0762` per entry).

That computation (the layouts, the decoding lemma behind the pair count, Matveev's theorem inside
it, and the exact check on 750 MB of tables) is the hypothesis `Base10Counts`, stated with a
little room: `10.135` and `3.2047`, constant 1. Lean proves the rest: the second moment
(`card_sq_le`: distinct values `≥ layouts² / pairs`, so at least `(10.135 / 3.2047)^(2n) > 10^n`),
the padding of a run to whole copies, and the reduction to density 1 along a subsequence of
lengths (`Reduction.lean`).
-/
import PtpLean.Reduction
import Mathlib.Algebra.Order.Chebyshev

namespace PtpLean

/-- **The second moment.** A multiset of `L` values with `P = Σ (multiplicity)²` pairs of equal
values has at least `L² / P` distinct values (Cauchy–Schwarz). -/
theorem card_sq_le (M : Multiset ℕ) :
    ((Multiset.card M : ℕ) : ℝ) ^ 2 ≤
      (M.toFinset.card : ℝ) * ∑ y ∈ M.toFinset, ((M.count y : ℕ) : ℝ) ^ 2 := by
  have h1 : ((Multiset.card M : ℕ) : ℝ) = ∑ y ∈ M.toFinset, ((M.count y : ℕ) : ℝ) := by
    exact_mod_cast (Multiset.toFinset_sum_count_eq M).symm
  rw [h1]
  exact sq_sum_le_card_mul_sum_sq

/-- The repeated digits of base 10. -/
def pat10 : List ℕ := [3, 5, 7]

/-- **The base-10 counts (hypothesis).** For each start phase `h` and length `n`, a multiset of
values (one per layout), each a positive integer made by the `n` digits of `357…` from phase `h`;
for arbitrarily large `n` some phase has more than `10.135^n` of them; and for every `h` and `n`
the ordered pairs of equal values number at most `3.2047^(2n)`. -/
def Base10Counts : Prop :=
  ∃ M : ℕ → ℕ → Multiset ℕ,
    (∀ h n, ∀ y ∈ M h n, 1 ≤ y ∧ Makes 10 (piece pat10 h n) y) ∧
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ h < 3, (10135 / 1000 : ℝ) ^ n ≤ Multiset.card (M h n)) ∧
    (∀ h n, ∑ y ∈ (M h n).toFinset, (((M h n).count y : ℕ) : ℝ) ^ 2 ≤
      (32047 / 10000 : ℝ) ^ (2 * n))

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 10**, given the
counts (`Base10Counts`, a hypothesis). -/
theorem orderlyFriedman_density_one_base10 (hC : Base10Counts) :
    HasDensityOne (OrderlyFriedman 10) := by
  obtain ⟨M, hMk, hlay, hpair⟩ := hC
  refine hasDensityOne_of_runs (b := 10) (S := pat10) (by norm_num) (by simp [pat10])
    (by decide) (by decide) (lam := (10135 / 1000 : ℝ) ^ 2 / (32047 / 10000 : ℝ) ^ 2)
    (c0 := 1) (by norm_num) one_pos fun N => ?_
  obtain ⟨n, hn, h, hh, hcard⟩ := hlay N
  refine ⟨n, hn, h, hh, (M h n).toFinset,
    fun k hk => hMk h n k (Multiset.mem_toFinset.mp hk), ?_⟩
  have hcs := card_sq_le (M h n)
  have hP := hpair h n
  have hm0 : (0 : ℝ) ≤ (10135 / 1000 : ℝ) ^ n := by positivity
  have h2 : ((10135 / 1000 : ℝ) ^ n) ^ 2 ≤ ((Multiset.card (M h n) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hm0 hcard 2
  have hD0 : (0 : ℝ) ≤ ((M h n).toFinset.card : ℝ) := by positivity
  have h3 : ((Multiset.card (M h n) : ℕ) : ℝ) ^ 2 ≤
      ((M h n).toFinset.card : ℝ) * (32047 / 10000 : ℝ) ^ (2 * n) :=
    hcs.trans (mul_le_mul_of_nonneg_left hP hD0)
  have ht0 : (0 : ℝ) < (32047 / 10000 : ℝ) ^ (2 * n) := by positivity
  rw [one_mul, div_pow, ← pow_mul, ← pow_mul, div_le_iff₀ ht0]
  calc (10135 / 1000 : ℝ) ^ (2 * n) = ((10135 / 1000 : ℝ) ^ n) ^ 2 := by ring
    _ ≤ _ := h2.trans h3

end PtpLean
