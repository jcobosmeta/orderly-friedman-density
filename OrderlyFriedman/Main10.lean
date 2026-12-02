/-
# Orderly Friedman numbers have density 1 in base 10 (given the counts)

The paper proves base 10 with *layouts* (nested towers with contexts, pieces of up to 11 digits)
and a *second moment*: if runs of `n` digits have many layouts and few pairs of layouts with the
same value, they have many distinct values. Its exact check shows, for the pattern `357…`:

* layouts: the layout counts grow faster than `10.1353^n` along a subsequence (their generating
  function diverges at `z = 1/10.1353`);
* pairs: the pairs of layouts with equal chains number at most `C · 3.2047^(2n)` for every `n`
  (the pair generating function converges at `s = 1/3.2047`, total at most `0.0762` per entry).

The layouts are defined here (`Ctx10.lean`: the certificate's value and context sets, the five
kinds of level, values and chains), and Lean proves that each valid layout is made by its digits
(`Ctx.val_makes`) and that two valid layouts with equal values have equal chains (`Ctx.decode`,
from Matveev's theorem, the hypothesis `MatveevRational`). What stays a hypothesis,
`Base10Counts`, is the counting: some certificate and some finite families of valid layouts with
more than `10.135^n` layouts for infinitely many `n` and at most `3.2047^(2n)` pairs with equal
chains for every `n` (the paper's Lemmas L and P and its exact check; a little room: `10.135`,
`3.2047`, constant 1). Lean proves the rest: the second moment (`card_sq_le_pairs`: distinct
values `≥ layouts² / pairs`, so at least `(10.135 / 3.2047)^(2n) > 10^n`), the padding of a run
to whole copies, and the reduction to density 1 along a subsequence of lengths
(`Reduction.lean`).
-/
import OrderlyFriedman.Reduction
import OrderlyFriedman.Ctx10Decode
import Mathlib.Algebra.Order.Chebyshev

namespace OrderlyFriedman

/-- **The second moment.** A finite set of `L` objects whose values `f` have `Π` ordered pairs of
equal values has at least `L² / Π` distinct values (Cauchy–Schwarz on the fibers). -/
theorem card_sq_le_pairs {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (f : α → β) :
    ((s.card : ℕ) : ℝ) ^ 2 ≤
      ((s.image f).card : ℝ) * (((s ×ˢ s).filter (fun q => f q.1 = f q.2)).card : ℝ) := by
  set fib := fun y => s.filter (fun a => f a = y)
  have h1 : s.card = ∑ y ∈ s.image f, (fib y).card := Finset.card_eq_sum_card_image f s
  have h2 : ((s ×ˢ s).filter (fun q => f q.1 = f q.2)).card =
      ∑ y ∈ s.image f, (fib y).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => f q.1) (t := s.image f)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨a, a'⟩
      simp only [Finset.mem_filter, Finset.mem_product, fib]
      constructor
      · rintro ⟨⟨⟨ha, ha'⟩, he⟩, hy⟩
        exact ⟨⟨ha, hy⟩, ha', he ▸ hy⟩
      · rintro ⟨⟨ha, hy⟩, ha', hy'⟩
        exact ⟨⟨⟨ha, ha'⟩, hy.trans hy'.symm⟩, hy⟩
    · intro q hq
      exact Finset.mem_image_of_mem f (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  rw [h1, h2]
  push_cast
  exact sq_sum_le_card_mul_sum_sq

/-- The repeated digits of base 10. -/
def pat10 : List ℕ := [3, 5, 7]

/-- **The base-10 counts (hypothesis).** A certificate `C` for the pattern `357…` (value sets per
piece and context sets per class, with the properties `Ctx.Cert` lists) and, for each start
phase `h` and length `n`, a finite set of valid layouts of `n` digits from phase `h`, such that
for arbitrarily large `n` some phase has at least `10.135^n` layouts, and for every `h` and `n`
the ordered pairs of these layouts with equal chains number at most `3.2047^(2n)`. -/
def Base10Counts : Prop :=
  ∃ C : Ctx.Cert 10 pat10, ∃ F : ℕ → ℕ → Finset Ctx.Lay,
    (∀ h n, ∀ φ ∈ F h n, Ctx.Valid C h φ ∧ φ.len = n) ∧
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ h < 3, (10135 / 1000 : ℝ) ^ n ≤ (F h n).card) ∧
    (∀ h n, ((((F h n) ×ˢ (F h n)).filter (fun q => q.1.chain = q.2.chain)).card : ℝ) ≤
      (32047 / 10000 : ℝ) ^ (2 * n))

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 10**, given
Matveev's theorem and the counts (`Base10Counts`); both are hypotheses. -/
theorem orderlyFriedman_density_one_base10 (hM : MatveevRational) (hC : Base10Counts) :
    HasDensityOne (OrderlyFriedman 10) := by
  obtain ⟨C, F, hF, hlay, hpair⟩ := hC
  refine hasDensityOne_of_runs (b := 10) (S := pat10) (by norm_num) (by simp [pat10])
    (by decide) (by decide) (lam := (10135 / 1000 : ℝ) ^ 2 / (32047 / 10000 : ℝ) ^ 2)
    (c0 := 1) (by norm_num) one_pos fun N => ?_
  obtain ⟨n, hn, h, hh, hcard⟩ := hlay N
  refine ⟨n, hn, h, hh, (F h n).image Ctx.Lay.val, fun k hk => ?_, ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hv, hlen⟩ := hF h n φ hφ
    refine ⟨le_trans Nat.one_le_two_pow (Ctx.lam_big C hv), ?_⟩
    rw [← hlen]
    exact Ctx.val_makes C φ h hv
  -- equal values force equal chains
  have hsub : ((F h n) ×ˢ (F h n)).filter (fun q => q.1.val = q.2.val) ⊆
      ((F h n) ×ˢ (F h n)).filter (fun q => q.1.chain = q.2.chain) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨hq.1, Ctx.decode hM C _ _ _ _ (hF h n _ hq.1.1).1 (hF h n _ hq.1.2).1 hq.2⟩
  have hP : ((((F h n) ×ˢ (F h n)).filter (fun q => q.1.val = q.2.val)).card : ℝ) ≤
      (32047 / 10000 : ℝ) ^ (2 * n) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) (hpair h n)
  have hcs := card_sq_le_pairs (F h n) Ctx.Lay.val
  have hm0 : (0 : ℝ) ≤ (10135 / 1000 : ℝ) ^ n := by positivity
  have h2 : ((10135 / 1000 : ℝ) ^ n) ^ 2 ≤ (((F h n).card : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hm0 hcard 2
  have hD0 : (0 : ℝ) ≤ (((F h n).image Ctx.Lay.val).card : ℝ) := by positivity
  have h3 : (((F h n).card : ℕ) : ℝ) ^ 2 ≤
      (((F h n).image Ctx.Lay.val).card : ℝ) * (32047 / 10000 : ℝ) ^ (2 * n) :=
    hcs.trans (mul_le_mul_of_nonneg_left hP hD0)
  have ht0 : (0 : ℝ) < (32047 / 10000 : ℝ) ^ (2 * n) := by positivity
  rw [one_mul, div_pow, ← pow_mul, ← pow_mul, div_le_iff₀ ht0]
  calc (10135 / 1000 : ℝ) ^ (2 * n) = ((10135 / 1000 : ℝ) ^ n) ^ 2 := by ring
    _ ≤ _ := h2.trans h3

end OrderlyFriedman
