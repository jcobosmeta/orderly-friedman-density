/-
# Orderly Friedman numbers have density 1 in base 5

The pieces fit together like this (paper, Proposition 3.3 and Section 5):

* `Base5`, `Cert5`: runs of `234…` make many distinct integers (Brand's towers, `count5_900`,
  and the kernel-checked witnesses behind `cert5`);
* `Infix`: a window of copies of `234`, followed by `k` digits, makes a term whenever the last
  copies of the window make `k`;
* `Positions`: enough such positions `k` give density 1.

`base5_windows` is the asymptotic step in between: the window can be chosen so that the number
of positions beats `m · 5^(m+1)` by any factor.
-/
import OrderlyFriedman.Cert5
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrderlyFriedman

/-- Every run of whole copies of `234` has a layout. -/
theorem count5_mul3 (n : ℕ) : 1 ≤ count Q5 3 6 0 (3 * n) := by
  induction n with
  | zero => simp [count_zero Q5 6 (show 0 < 3 by norm_num)]
  | succ n ih =>
    have := count_mul_le Q5 (P := 3) (by norm_num) 6 (h := 0) (by norm_num) 3 (3 * n) (by norm_num)
    rw [show 3 * (n + 1) = 3 + 3 * n by ring]
    calc 1 = 1 * 1 := rfl
      _ ≤ count Q5 3 6 0 3 * count Q5 3 6 0 (3 * n) := Nat.mul_le_mul count5_3 ih
      _ ≤ _ := this

/-- Long runs: `900 q + 3 n` digits have at least `count(900) ^ q` layouts. -/
theorem count5_pow (q n : ℕ) :
    count Q5 3 6 0 900 ^ q ≤ count Q5 3 6 0 (900 * q + 3 * n) := by
  induction q with
  | zero => simpa using count5_mul3 n
  | succ q ih =>
    have := count_mul_le Q5 (P := 3) (by norm_num) 6 (h := 0) (by norm_num) 900
      (900 * q + 3 * n) (by norm_num)
    rw [show 900 * (q + 1) + 3 * n = 900 + (900 * q + 3 * n) by ring, pow_succ']
    exact le_trans (Nat.mul_le_mul_left _ ih) this

/-- The growth step. With `A = count(900) > 5^900` and `ρ = A / 5^900 > 1`, a run of `3c`
digits has at least `A^q` layouts, `q = ⌊c/300⌋`. With `r = 69^(69 j)` copies in the window,
what is needed, `5^(3r+1) · 3r ≤ ε A^q`, follows from `C q² ≤ ε ρ^q` (because `5^(6j) ≤ r` and
`r ≤ 600 (q + 1)`), which holds for all large `q` since `q² / ρ^q → 0`. -/
theorem base5_windows (ε : ℝ) (hε : 0 < ε) : ∃ j c : ℕ, 1 ≤ j ∧ 1 ≤ c ∧
    infixOverhead 5 3 j + c = 69 ^ (j * 69) ∧
    (5 : ℝ) ^ (3 * (infixOverhead 5 3 j + c) + 1) * ((3 * (infixOverhead 5 3 j + c) : ℕ) : ℝ) ≤
      ε * count Q5 3 6 0 (3 * c) := by
  -- the growth rate above 5^900 per 900 digits; F = 5^900 and L = 5^1027 stay symbols, so that
  -- no tactic tries to write out their digits
  obtain ⟨A, hAdef⟩ : ∃ A, A = count Q5 3 6 0 900 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = 5 ^ 900 := ⟨_, rfl⟩
  have hFA : F < A := by rw [hF, hAdef]; exact count5_900
  have hFpos : 0 < F := by rw [hF]; exact pow_pos (by norm_num) _
  have hFR : (F : ℝ) = (5 : ℝ) ^ 900 := by rw [hF, Nat.cast_pow, Nat.cast_ofNat]
  have hF0 : (0 : ℝ) < F := by exact_mod_cast hFpos
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = A / F := ⟨_, rfl⟩
  have hρ : 1 < ρ := by
    rw [hρdef, lt_div_iff₀ hF0, one_mul]
    exact_mod_cast hFA
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨L, hL, hLpos⟩ : ∃ L : ℝ, L = 5 ^ 1027 ∧ 0 < L := ⟨_, rfl, pow_pos (by norm_num) _⟩
  -- q² / ρ^q → 0: from some Q0 on, C q² < ε ρ^q
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 3 * 600 ^ 2 * L * 4 := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; exact mul_pos (mul_pos (by norm_num) hLpos) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hρ
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (div_pos hε hCpos)))
  -- the window: j copies in r's exponent, r copies in all, c of them for k
  obtain ⟨j, hj⟩ : ∃ j, j = 10 * (Q0 + 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 69 ^ (j * 69) := ⟨_, rfl⟩
  have hrj : 69 * j < r := by
    rw [hr, mul_comm j]
    exact Nat.lt_pow_self (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = r - (43 + 2 * j) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c / 300 := ⟨_, rfl⟩
  have hov : infixOverhead 5 3 j = 43 + 2 * j := by unfold infixOverhead; omega
  refine ⟨j, c, by omega, by omega, by rw [hov, ← hr]; omega, ?_⟩
  rw [hov, show 43 + 2 * j + c = r by omega]
  -- the facts in ℕ
  have hcount : A ^ q ≤ count Q5 3 6 0 (3 * c) := by
    have := count5_pow q (c % 300)
    rwa [← hAdef, show 900 * q + 3 * (c % 300) = 3 * c by omega] at this
  have hq0 : Q0 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hr600 : r ≤ 600 * (q + 1) := by omega
  obtain ⟨e, he⟩ : ∃ e, e = 3 * r + 1 - 900 * q := ⟨_, rfl⟩
  have hexp : 3 * r + 1 = 900 * q + e := by omega
  have hele : e ≤ 1027 + 6 * j := by omega
  have h56 : 5 ^ (6 * j) ≤ r := by
    rw [hr]
    calc 5 ^ (6 * j) ≤ 69 ^ (6 * j) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 69 ^ (j * 69) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the same in ℝ
  have hcountR : (A : ℝ) ^ q ≤ count Q5 3 6 0 (3 * c) := by exact_mod_cast hcount
  have hAq : (A : ℝ) ^ q = (F : ℝ) ^ q * ρ ^ q := by
    rw [hρdef, div_pow]
    field_simp
  have hQ : C * (q : ℝ) ^ 2 < ε * ρ ^ q := by
    have := hQ0 q hq0
    rw [div_lt_div_iff₀ (pow_pos hρ0 _) hCpos] at this
    linarith
  have h56R : (5 : ℝ) ^ (6 * j) ≤ r := by exact_mod_cast h56
  have h5e : (5 : ℝ) ^ e ≤ L * r := by
    calc (5 : ℝ) ^ e ≤ 5 ^ (1027 + 6 * j) := pow_le_pow_right₀ (by norm_num) hele
      _ = L * 5 ^ (6 * j) := by rw [pow_add, hL]
      _ ≤ L * r := by gcongr
  have h5split : (5 : ℝ) ^ (3 * r + 1) = (F : ℝ) ^ q * 5 ^ e := by
    rw [hexp, pow_add, pow_mul, hFR]
  have hrR : (r : ℝ) ≤ 600 * (q + 1) := by exact_mod_cast hr600
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2 : ((q : ℝ) + 1) ^ 2 ≤ 4 * (q : ℝ) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hq1R) (show (0 : ℝ) ≤ 3 * q + 1 by positivity)
    linarith [h]
  have hr0 : (0 : ℝ) ≤ r := by positivity
  calc (5 : ℝ) ^ (3 * r + 1) * ((3 * r : ℕ) : ℝ)
      = (F : ℝ) ^ q * (5 ^ e * (3 * r)) := by rw [h5split]; push_cast; ring
    _ ≤ (F : ℝ) ^ q * (L * r * (3 * r)) := by gcongr
    _ = (F : ℝ) ^ q * ((3 * L) * (r : ℝ) ^ 2) := by ring
    _ ≤ (F : ℝ) ^ q * ((3 * L) * (600 * (q + 1)) ^ 2) := by gcongr
    _ = (F : ℝ) ^ q * ((3 * 600 ^ 2 * L) * ((q : ℝ) + 1) ^ 2) := by ring
    _ ≤ (F : ℝ) ^ q * ((3 * 600 ^ 2 * L) * (4 * (q : ℝ) ^ 2)) := by gcongr
    _ = (F : ℝ) ^ q * (C * (q : ℝ) ^ 2) := by rw [hC]; ring
    _ ≤ (F : ℝ) ^ q * (ε * ρ ^ q) := by gcongr
    _ = ε * (A : ℝ) ^ q := by rw [hAq]; ring
    _ ≤ ε * count Q5 3 6 0 (3 * c) := by gcongr

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 5.** -/
theorem orderlyFriedman_density_one_base5 : HasDensityOne (OrderlyFriedman 5) := by
  refine hasDensityOne_of_windows (b := 5) (by norm_num) fun ε hε => ?_
  obtain ⟨j, c, hj, hc, hr, hbig⟩ := base5_windows ε hε
  have hσ : Expr.chunkValue 5 pat5 = 69 := by decide
  obtain ⟨T, hT, hTm⟩ := cert5.exists_values (h := 0) (n := 3 * c) (by decide) (by decide)
    (by omega)
  have hT' : count Q5 3 6 0 (3 * c) ≤ T.card := hT
  have hlen : (rep pat5 (infixOverhead 5 3 j + c)).length = 3 * (infixOverhead 5 3 j + c) := by
    rw [length_rep]; rfl
  refine ⟨rep pat5 (infixOverhead 5 3 j + c), T, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  · intro d hd
    have := mem_rep hd
    simp only [pat5, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [hlen]
    refine hbig.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    exact_mod_cast hT'
  · intro k hk x t N hx ht hN
    obtain ⟨hk2, hkm⟩ := hTm k hk
    have hkm' : Makes 5 (rep pat5 c) k := by
      rw [← piece_zero_mul]
      exact hkm
    refine orderlyFriedman_infix (S := pat5) (j := j) (c := c) (by norm_num) (by simp [pat5])
      (by simp [pat5]) ?_ hj (by rw [hσ]; exact hr) (by omega) hkm' hx ht hN
    intro d hd
    simp only [pat5, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega

end OrderlyFriedman
