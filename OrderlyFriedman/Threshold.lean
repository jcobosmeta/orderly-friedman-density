/-
# Explicit decoding thresholds from Matveev's theorem

The slot encodings need the decoding threshold below a fixed power of two (`NestDecoder.hz`), so
it is explicit here. Matveev's exponent is `K = 1.4 · 30^6 · 3^4.5 · (B log 2)^3`, bounded with
decimals (`matveevK_le`: `3^4.5 ≤ 140.3`, `log 2 < 0.6931471808`).

* `matveev_threshold`: for `E > 4 (3 + Kn (a + k))`, where `K ≤ Kn`, `2B + 3 ≤ 2^a` and
  `8 Kn ≤ 2^k`, Matveev's bound beats `2^(T+2) / 2^E` for every `y` bound `2^T` with
  `2T ≤ E + 2`, so a `y` up to `2^(E/2)` still decodes. Only `log x ≤ x - 1` and decimal bounds
  on `log 2` are used.
* `matveev_threshold_sharp`: the inequality checked at one exponent `E₁` in decimals and carried
  to every larger one; `matveev_threshold_4096` is the paper's `2^78` for 4096-bit values (margin
  0.86%), which level-1 slots in bases 9 and 10 would need.
* `matveevK_64`, `matveevK_4096`: `K < 2^56` for values below `2^64`, `K < 2^74` below `2^4096`.
-/
import OrderlyFriedman.Matveev

namespace OrderlyFriedman

/-- `3^4.5 ≤ 140.3`, since `3^9 = 19683 ≤ 140.3² = 19684.09`. -/
theorem three_rpow_le : (3 : ℝ) ^ (4.5 : ℝ) ≤ 140.3 := by
  have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = 3 ^ 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (4.5 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := by positivity
  nlinarith [hsq]

/-- Matveev's exponent with decimal constants: `K ≤ 1.4 · 30^6 · 140.3 · (B · 0.6931471808)^3`. -/
theorem matveevK_le (B : ℕ) :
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
        exact mul_le_mul_of_nonneg_left three_rpow_le (by norm_num)
    _ ≤ 1.4 * 30 ^ 6 * 140.3 * ((B : ℝ) * 0.6931471808) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- **The threshold.** If `K ≤ Kn`, `2B + 3 ≤ 2^a` and `8 Kn ≤ 2^k`, then
for every `E > 4 (3 + Kn (a + k))` and every `T` with `2 T ≤ E + 2`, Matveev's bound beats
`2^(T+2) / 2^E`. -/
theorem matveev_threshold {B Kn a k : ℕ} (hB : 1 ≤ B) (hK : matveevK B ≤ Kn)
    (ha : 2 * B + 3 ≤ 2 ^ a) (hk : 8 * Kn ≤ 2 ^ k) {T E : ℕ} (hT : 2 * T ≤ E + 2)
    (hE : 4 * (3 + Kn * (a + k)) < E) :
    (2 : ℝ) ^ (T + 2) / 2 ^ E < matveevF B (B * (E + 1) + 1) := by
  set K := matveevK B with hKdef
  have hKpos : 0 < K := matveevK_pos hB
  set L2 := Real.log 2 with hL2
  have hL2lo : (0.6931471803 : ℝ) < L2 := by rw [hL2]; exact Real.log_two_gt_d9
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have hEpos : (0 : ℝ) < E := by linarith
  set M : ℝ := ((B * (E + 1) + 1 : ℕ) : ℝ) + 2 with hM
  have hMpos : 0 < M := by rw [hM]; positivity
  have hMle : M ≤ (2 : ℝ) ^ a * E := by
    have hBR : (0 : ℝ) ≤ B := by positivity
    have h1 : M ≤ (2 * (B : ℝ) + 3) * E := by rw [hM]; push_cast; nlinarith
    have h2 : (2 * (B : ℝ) + 3) ≤ (2 : ℝ) ^ a := by exact_mod_cast ha
    nlinarith
  have hlogM : Real.log M ≤ a * L2 + Real.log E := by
    calc Real.log M ≤ Real.log ((2 : ℝ) ^ a * E) := Real.log_le_log hMpos hMle
      _ = a * L2 + Real.log E := by
        rw [Real.log_mul (by positivity) hEpos.ne', Real.log_pow]
  have hlogE : Real.log E ≤ k * L2 + E / 2 ^ k - 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E / 2 ^ k by positivity)
    rw [Real.log_div hEpos.ne' (by positivity), Real.log_pow] at this
    linarith
  have hKE : K * (E / 2 ^ k) ≤ E / 8 := by
    have h8 : 8 * K ≤ (2 : ℝ) ^ k := by
      have : (8 * Kn : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk
      linarith
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ h2k (by norm_num)]
    nlinarith
  have hKlogM : K * Real.log M ≤ (Kn : ℝ) * (a + k) * L2 + E / 8 - K := by
    have h1 : K * Real.log M ≤ K * ((a + k) * L2 + E / 2 ^ k - 1) := by
      apply mul_le_mul_of_nonneg_left _ hKpos.le
      linarith
    have h2 : K * ((a + k) * L2) ≤ (Kn : ℝ) * ((a + k) * L2) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    nlinarith
  have hE' : 4 * ((3 : ℝ) + Kn * (a + k)) < E := by exact_mod_cast hE
  have hTR : 2 * (T : ℝ) ≤ E + 2 := by exact_mod_cast hT
  -- (E - T - 2) log 2 ≥ (E/2 - 3) log 2 > Kn (a + k) log 2 + E/8 ≥ K (1 + log M)
  have hkey : K + K * Real.log M < ((E : ℝ) - T - 2) * L2 := by
    have hA : ((E : ℝ) / 2 - 3) * L2 ≤ ((E : ℝ) - T - 2) * L2 := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
    have hB' : (E : ℝ) / 8 ≤ E * L2 / 4 := by nlinarith
    have hC : (3 + (Kn : ℝ) * (a + k)) * L2 < E * L2 / 4 := by nlinarith
    nlinarith
  have hlhs : Real.log ((2 : ℝ) ^ (T + 2) / 2 ^ E) = (T + 2) * L2 - E * L2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hrhs : Real.log (matveevF B (B * (E + 1) + 1)) = -K + -K * Real.log M := by
    unfold matveevF
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hMpos _).ne', Real.log_exp,
      Real.log_rpow hMpos]
  have hFpos : 0 < matveevF B (B * (E + 1) + 1) := by
    unfold matveevF; exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hMpos _)
  rw [← Real.log_lt_log_iff (by positivity) hFpos, hlhs, hrhs]
  linarith

/-! ### The inequality at one exponent, carried to all larger ones

The inequality is checked at one exponent `E₁` with decimal bounds on `log 2` and
`3^4.5`, and carried to every `E ≥ E₁`: from `E₁` to `E` the left side grows by
`(E - E₁) log 2` and Matveev's side by at most `K (E - E₁) / E₁`, which is smaller as soon as
`K < E₁ log 2`. At `B = 4096`, `E₁ = 2^78` the margin is 0.86%, as in the paper. -/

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
    (matveevK_le 4096) h1 h2 h3 E hE

/-- For values below `2^64`: Matveev's exponent is below `2^56`. -/
theorem matveevK_64 : matveevK 64 ≤ ((2 ^ 56 : ℕ) : ℝ) :=
  (matveevK_le 64).trans (by norm_num)

/-- For values below `2^4096`: Matveev's exponent is below `2^74`. -/
theorem matveevK_4096 : matveevK 4096 ≤ ((2 ^ 74 : ℕ) : ℝ) :=
  (matveevK_le 4096).trans (by norm_num)

end OrderlyFriedman
