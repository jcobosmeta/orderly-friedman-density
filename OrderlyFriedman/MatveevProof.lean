import OrderlyFriedman.Matveev
import Matveev.AdditiveForm
import Mathlib.NumberTheory.Height.NumberField

/-!
# Matveev's theorem, proved

`MatveevRational` (`Matveev.lean`) was a hypothesis of every theorem from base 6 on. It is proved
here from the Lean proof of Matveev's theorem in
[lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) (a dependency of this
project, pinned to its release v0.1.0): its Corollary 2.3 in additive form, `Matveev.matveev_additive_of_le`,
specialized to `K = ℚ` with the real embedding.

For `ℚ` the degree is `D = 1`, so `D² log(eD) = 1`, and `log(eB) = 1 + log B`; the embedding is
real (`χ = 1`), and the constant is at most `C₁(n, 1) = (e/2) 30^(n+3) n^4.5 < 1.4 · 30^(n+3) n^4.5`.
The heights agree: Mathlib's `logHeight₁ q` is `log max(|num q|, den q)`, which is `ratHeight q`.
-/

namespace OrderlyFriedman

open Real Finset

/-- **Matveev's theorem, rational case, proved** (from `Matveev.matveev_additive_of_le`). -/
theorem matveevRational : MatveevRational := by
  intro n α b B A hα0 hα1 hB1 hB hAh hAl hA16 hΛ
  -- `n ≥ 1`: an empty sum is zero
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp) hΛ
    · exact h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set S : ℝ := ∑ j, (b j : ℝ) * Real.log (α j) with hS
  set ℓ : Fin n → ℂ := fun j => ((Real.log (α j) : ℝ) : ℂ) with hℓ
  have hsum : ∑ j, (b j : ℂ) * ℓ j = ((S : ℝ) : ℂ) := by
    rw [hS]; push_cast; rfl
  have hχ : Matveev.chi (algebraMap ℚ ℂ) = 1 := Matveev.chi_eq_one fun x => by simp
  have key := Matveev.matveev_additive_of_le (algebraMap ℚ ℂ) α ℓ
    (fun j => by
      have hpos : (0 : ℝ) < (α j : ℝ) := by exact_mod_cast hα0 j
      rw [hℓ, ← Complex.ofReal_exp, Real.exp_log hpos, eq_ratCast, Complex.ofReal_ratCast])
    b A
    (fun j => ⟨by rw [Rat.logHeight₁_eq_log_max]; exact hAh j,
      by rw [hℓ, Complex.norm_real, Real.norm_eq_abs]; exact hAl j, hA16 j⟩)
    B hB (by rw [hsum]; exact_mod_cast hΛ)
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, hχ, Fintype.card_fin, Module.finrank_self,
    Nat.cast_one, one_pow, mul_one, mul_one, log_exp, mul_one] at key
  -- compare the constants
  have hlogB : Real.log (exp 1 * B) = 1 + Real.log B := by
    rw [Real.log_mul (exp_pos 1).ne' (by linarith), log_exp]
  have hC : Matveev.C1min n 1 ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
    refine (min_le_left _ _).trans ?_
    rw [Matveev.C1, show (4.5 : ℝ) = 1 + 3.5 by norm_num, rpow_add hn0, rpow_one]
    have he := exp_one_lt_d9
    have h30 : (0 : ℝ) ≤ 30 ^ (n + 3) * (n : ℝ) * (n : ℝ) ^ (3.5 : ℝ) := by positivity
    push_cast
    nlinarith
  have hP : 0 ≤ ∏ j, A j := prod_nonneg fun j _ => le_trans (by norm_num) (hA16 j)
  have hL : 0 ≤ 1 + Real.log B := by have := Real.log_nonneg hB1; linarith
  rw [hlogB] at key
  have hmono : Matveev.C1min n 1 * (1 + Real.log B) * ∏ j, A j ≤
      1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * ∏ j, A j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL) hP
  linarith

end OrderlyFriedman
