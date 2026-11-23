/-
# A sharp decoding threshold (4096-bit values)

`Threshold.lean` gives a threshold that is crude but enough for bases 6 and 7. Base 10 (and base
9 with level-1 slots) uses 4096-bit values with level-1 exponents from `2^78`, where the paper's
margin is 0.86%; the crude bound only reaches about `2^82`. This file proves the inequality with
decimal bounds on `log 2` and `3^4.5`: `matveev_threshold_4096`.
-/
import PtpLean.Threshold

namespace PtpLean

/-! ### The inequality at one exponent, carried to all larger ones

The inequality is checked at one exponent `E₁` with decimal bounds on `log 2` and
`3^4.5`, and carried to every `E ≥ E₁`: from `E₁` to `E` the left side grows by
`(E - E₁) log 2` and Matveev's side by at most `K (E - E₁) / E₁`, which is smaller as soon as
`K < E₁ log 2`. At `B = 4096`, `E₁ = 2^78` the margin is 0.86%, as in the paper. -/

/-- `3^4.5 ≤ 140.3`, since `3^9 = 19683 ≤ 140.3² = 19684.09`. -/
theorem three_rpow_le_sharp : (3 : ℝ) ^ (4.5 : ℝ) ≤ 140.3 := by
  have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = 3 ^ 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (4.5 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := by positivity
  nlinarith [hsq]

/-- Matveev's exponent with decimal constants: `K ≤ 1.4 · 30^6 · 140.3 · (B · 0.6931471808)^3`. -/
theorem matveevK_le_sharp (B : ℕ) :
    matveevK B ≤ 1.4 * 30 ^ 6 * 140.3 * ((B : ℝ) * 0.6931471808) ^ 3 := by
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have h1 : ((B : ℝ) * Real.log 2) ^ 3 ≤ ((B : ℝ) * 0.6931471808) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlog.le hB0) 3
  unfold matveevK
  have hpos : (0 : ℝ) ≤ ((B : ℝ) * Real.log 2) ^ 3 := by positivity
  calc 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * ((B : ℝ) * Real.log 2) ^ 3
      ≤ 1.4 * 30 ^ 6 * 140.3 * ((B : ℝ) * Real.log 2) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact mul_le_mul_of_nonneg_left three_rpow_le_sharp (by norm_num)
    _ ≤ 1.4 * 30 ^ 6 * 140.3 * ((B : ℝ) * 0.6931471808) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- **The sharp threshold.** With `K ≤ Kq`, `2^a ≤ M₁ = B (E₁ + 1) + 3`, `Kq ≤ 0.69 E₁`, and the
inequality at `E₁` in decimals,
`Kq (1 + 0.6931471808 a + (M₁ - 2^a) / 2^a) < 0.6931471803 (E₁ - B - 2)`,
every exponent `E ≥ E₁` makes `2^(B+2) / 2^E` smaller than Matveev's bound. -/
theorem matveev_threshold_sharp {B E₁ a : ℕ} (hB : 1 ≤ B) {Kq : ℝ} (hK : matveevK B ≤ Kq)
    (hM₁ : 2 ^ a ≤ B * (E₁ + 1) + 3) (hKE : Kq ≤ (E₁ : ℝ) * 0.69)
    (hmain : Kq * (1 + (a : ℝ) * 0.6931471808 +
        (((B * (E₁ + 1) + 3 : ℕ) : ℝ) - 2 ^ a) / 2 ^ a) < ((E₁ : ℝ) - B - 2) * 0.6931471803)
    (E : ℕ) (hE : E₁ ≤ E) :
    (2 : ℝ) ^ (B + 2) / 2 ^ E < matveevF B (B * (E + 1) + 1) := by
  set K := matveevK B with hKdef
  have hKpos : 0 < K := matveevK_pos hB
  set L2 := Real.log 2 with hL2
  have hlo : (0.6931471803 : ℝ) < L2 := Real.log_two_gt_d9
  have hup : L2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hE₁pos : (0 : ℝ) < E₁ := by
    have : (0 : ℝ) < Kq := lt_of_lt_of_le hKpos hK
    nlinarith
  have hEE : (E₁ : ℝ) ≤ E := by exact_mod_cast hE
  have hEpos : (0 : ℝ) < E := lt_of_lt_of_le hE₁pos hEE
  set M₁ : ℝ := ((B * (E₁ + 1) + 3 : ℕ) : ℝ) with hM₁def
  set M : ℝ := ((B * (E + 1) + 1 : ℕ) : ℝ) + 2 with hMdef
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have hM₁a : (2 : ℝ) ^ a ≤ M₁ := by rw [hM₁def]; exact_mod_cast hM₁
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le h2a hM₁a
  have hMpos : 0 < M := by rw [hMdef]; positivity
  -- log M₁ ≤ a log 2 + (M₁ - 2^a) / 2^a
  have hlogM₁ : Real.log M₁ ≤ a * L2 + (M₁ - 2 ^ a) / 2 ^ a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < M₁ / 2 ^ a by positivity)
    rw [Real.log_div hM₁pos.ne' h2a.ne', Real.log_pow] at h
    have : M₁ / 2 ^ a - 1 = (M₁ - 2 ^ a) / 2 ^ a := by field_simp
    rw [this] at h
    linarith
  -- M ≤ M₁ E / E₁, so log M ≤ log M₁ + (E - E₁) / E₁
  have hMle : M * E₁ ≤ M₁ * E := by
    rw [hMdef, hM₁def]; push_cast
    have hBR : (0 : ℝ) ≤ B := by positivity
    nlinarith
  have hlogM : Real.log M ≤ Real.log M₁ + (E - E₁) / E₁ := by
    have hratio : M / M₁ ≤ E / E₁ := by
      rw [div_le_div_iff₀ hM₁pos hE₁pos]; linarith
    have h1 : Real.log (M / M₁) ≤ Real.log (E / E₁) :=
      Real.log_le_log (by positivity) hratio
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E / E₁ by positivity)
    rw [Real.log_div hMpos.ne' hM₁pos.ne'] at h1
    have : (E : ℝ) / E₁ - 1 = (E - E₁) / E₁ := by field_simp
    linarith
  -- K (E - E₁) / E₁ ≤ (E - E₁) log 2
  have hKstep : K * ((E - E₁) / E₁) ≤ (E - E₁) * L2 := by
    have hd : (0 : ℝ) ≤ E - E₁ := by linarith
    rw [mul_div_assoc', div_le_iff₀ hE₁pos]
    have : K ≤ E₁ * L2 := by nlinarith
    nlinarith
  -- K (1 + log M₁) ≤ Kq (1 + 0.6931471808 a + (M₁ - 2^a) / 2^a)
  have hδ : (0 : ℝ) ≤ (M₁ - 2 ^ a) / 2 ^ a := div_nonneg (by linarith) h2a.le
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hK1 : K * (1 + Real.log M₁) ≤ Kq * (1 + (a : ℝ) * 0.6931471808 + (M₁ - 2 ^ a) / 2 ^ a) := by
    have hin : 1 + Real.log M₁ ≤ 1 + (a : ℝ) * 0.6931471808 + (M₁ - 2 ^ a) / 2 ^ a := by
      nlinarith
    have hin0 : 0 ≤ 1 + Real.log M₁ := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ M₁ by
        have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
        linarith)
      linarith
    calc K * (1 + Real.log M₁) ≤ Kq * (1 + Real.log M₁) :=
          mul_le_mul_of_nonneg_right hK hin0
      _ ≤ _ := mul_le_mul_of_nonneg_left hin (le_trans hKpos.le hK)
  -- (E₁ - B - 2) · 0.6931471803 ≤ (E₁ - B - 2) log 2 (the left side is positive)
  have hpos₁ : (0 : ℝ) < (E₁ : ℝ) - B - 2 := by
    have hKq : 0 < Kq := lt_of_lt_of_le hKpos hK
    have : 0 < Kq * (1 + (a : ℝ) * 0.6931471808 + (M₁ - 2 ^ a) / 2 ^ a) := by positivity
    nlinarith
  have hE₁L : ((E₁ : ℝ) - B - 2) * 0.6931471803 ≤ ((E₁ : ℝ) - B - 2) * L2 :=
    mul_le_mul_of_nonneg_left hlo.le hpos₁.le
  -- so K (1 + log M) < (E - B - 2) log 2
  have hkey : K * (1 + Real.log M) < ((E : ℝ) - B - 2) * L2 := by
    have : K * (1 + Real.log M) ≤ K * (1 + Real.log M₁) + K * ((E - E₁) / E₁) := by
      have := mul_le_mul_of_nonneg_left hlogM hKpos.le
      nlinarith
    nlinarith
  -- compare logarithms
  have hlhs : Real.log ((2 : ℝ) ^ (B + 2) / 2 ^ E) = (B + 2) * L2 - E * L2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hrhs : Real.log (matveevF B (B * (E + 1) + 1)) = -K + -K * Real.log M := by
    unfold matveevF
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hMpos _).ne', Real.log_exp,
      Real.log_rpow hMpos]
  have hFpos : 0 < matveevF B (B * (E + 1) + 1) := by
    unfold matveevF; exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hMpos _)
  rw [← Real.log_lt_log_iff (by positivity) hFpos, hlhs, hrhs]
  nlinarith

set_option maxRecDepth 200000 in
/-- **4096-bit values from `E₁ = 2^78` on** (the paper's threshold): every exponent `E ≥ 2^78`
makes `2^4098 / 2^E` smaller than Matveev's bound. -/
theorem matveev_threshold_4096 (E : ℕ) (hE : 2 ^ 78 ≤ E) :
    (2 : ℝ) ^ (4096 + 2) / 2 ^ E < matveevF 4096 (4096 * (E + 1) + 1) := by
  have h1 : 2 ^ 90 ≤ 4096 * (2 ^ 78 + 1) + 3 := by norm_num
  have h2 : (1.4 * 30 ^ 6 * 140.3 * (((4096 : ℕ) : ℝ) * 0.6931471808) ^ 3 : ℝ) ≤
      ((2 ^ 78 : ℕ) : ℝ) * 0.69 := by norm_num
  have h3 : (1.4 * 30 ^ 6 * 140.3 * (((4096 : ℕ) : ℝ) * 0.6931471808) ^ 3 : ℝ) *
      (1 + ((90 : ℕ) : ℝ) * 0.6931471808 + (((4096 * (2 ^ 78 + 1) + 3 : ℕ) : ℝ) - 2 ^ 90) / 2 ^ 90) <
      (((2 ^ 78 : ℕ) : ℝ) - ((4096 : ℕ) : ℝ) - 2) * 0.6931471803 := by norm_num
  exact matveev_threshold_sharp (B := 4096) (E₁ := 2 ^ 78) (a := 90) (by norm_num)
    (matveevK_le_sharp 4096) h1 h2 h3 E hE

end PtpLean
