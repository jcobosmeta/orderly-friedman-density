/-
# An explicit threshold from Matveev's theorem

`exists_threshold_of_matveev` says a threshold `E₀` exists for every `B`, but the slot encoding
needs it below a fixed power of two (`SlotDecoder.hz : E₀ ≤ 2^zmin`), so here it is explicit.

Matveev's exponent is `K = 1.4 · 30^6 · 3^4.5 · (B log 2)^3`, at most `1.4 · 30^6 · 142 · B^3`.
For an exponent `E` past `2 (B + 2 + K (a + k))`, where `2B + 3 ≤ 2^a` and `4K ≤ 2^k`, the
exponential `2^E` beats Matveev's bound. Only two facts about `log` are used: `log x ≤ x - 1`
and `log 2 > 1/2`.

For bases 6 and 7 the pieces' values stay below `2^64`: then `K < 2^56`, and `E₀ < 2^64`, far
below the `2^73` that the level-1 exponents (`z ≥ 73`) already guarantee.
-/
import PtpLean.Matveev
import PtpLean.Slots

namespace PtpLean

/-- `3^4.5 ≤ 142`, since `3^9 = 19683 ≤ 142² = 20164`. -/
theorem three_rpow_le : (3 : ℝ) ^ (4.5 : ℝ) ≤ 142 := by
  have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = 3 ^ 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (4.5 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := by positivity
  nlinarith [hsq]

/-- Matveev's exponent for our form, bounded by a polynomial in `B` with rational
coefficients. -/
theorem matveevK_le (B : ℕ) : matveevK B ≤ 1.4 * 30 ^ 6 * 142 * (B : ℝ) ^ 3 := by
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have h1 : ((B : ℝ) * Real.log 2) ^ 3 ≤ (B : ℝ) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  unfold matveevK
  have h3 := three_rpow_le
  have hpos : (0 : ℝ) ≤ ((B : ℝ) * Real.log 2) ^ 3 := by positivity
  have hpos' : (0 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := by positivity
  calc 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * ((B : ℝ) * Real.log 2) ^ 3
      ≤ 1.4 * 30 ^ 6 * 142 * ((B : ℝ) * Real.log 2) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ hpos
        apply mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 1.4 * 30 ^ 6 * 142 * (B : ℝ) ^ 3 := by
        apply mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- **The explicit threshold.** If `K ≤ Kn`, `2B + 3 ≤ 2^a` and `4 Kn ≤ 2^k`, then every
exponent `E > 2 (B + 2 + Kn (a + k))` makes `2^(B+2) / 2^E` smaller than Matveev's bound at
`B (E + 1) + 1`. -/
theorem matveev_threshold {B Kn a k : ℕ} (hB : 1 ≤ B) (hK : matveevK B ≤ Kn)
    (ha : 2 * B + 3 ≤ 2 ^ a) (hk : 4 * Kn ≤ 2 ^ k) (E : ℕ)
    (hE : 2 * (B + 2 + Kn * (a + k)) < E) :
    (2 : ℝ) ^ (B + 2) / 2 ^ E < matveevF B (B * (E + 1) + 1) := by
  set K := matveevK B with hKdef
  have hKpos : 0 < K := matveevK_pos hB
  set L2 := Real.log 2 with hL2
  have hL2half : (1 / 2 : ℝ) < L2 := by rw [hL2]; linarith [Real.log_two_gt_d9]
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have hEpos : (0 : ℝ) < E := by linarith
  set M : ℝ := ((B * (E + 1) + 1 : ℕ) : ℝ) + 2 with hM
  have hMpos : 0 < M := by rw [hM]; positivity
  -- log M ≤ a log 2 + log E, since M ≤ (2B + 3) E ≤ 2^a E
  have hMle : M ≤ (2 : ℝ) ^ a * E := by
    have hBR : (0 : ℝ) ≤ B := by positivity
    have h1 : M ≤ (2 * (B : ℝ) + 3) * E := by rw [hM]; push_cast; nlinarith
    have h2 : (2 * (B : ℝ) + 3) ≤ (2 : ℝ) ^ a := by exact_mod_cast ha
    nlinarith
  have hlogM : Real.log M ≤ a * L2 + Real.log E := by
    calc Real.log M ≤ Real.log ((2 : ℝ) ^ a * E) := Real.log_le_log hMpos hMle
      _ = a * L2 + Real.log E := by
        rw [Real.log_mul (by positivity) hEpos.ne', Real.log_pow]
  -- log E ≤ k log 2 + E / 2^k - 1  (log x ≤ x - 1 at x = E / 2^k)
  have hlogE : Real.log E ≤ k * L2 + E / 2 ^ k - 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E / 2 ^ k by positivity)
    rw [Real.log_div hEpos.ne' (by positivity), Real.log_pow] at this
    linarith
  -- K E / 2^k ≤ E / 4
  have hKE : K * (E / 2 ^ k) ≤ E / 4 := by
    have h4 : 4 * K ≤ (2 : ℝ) ^ k := by
      have : (4 * Kn : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk
      linarith
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ h2k (by norm_num)]
    nlinarith
  -- so K log M ≤ Kn (a + k) log 2 + E / 4 - K
  have hKlogM : K * Real.log M ≤ (Kn : ℝ) * (a + k) * L2 + E / 4 - K := by
    have h1 : K * Real.log M ≤ K * ((a + k) * L2 + E / 2 ^ k - 1) := by
      apply mul_le_mul_of_nonneg_left _ hKpos.le
      linarith
    have h2 : K * ((a + k) * L2) ≤ (Kn : ℝ) * ((a + k) * L2) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    nlinarith
  -- E log 2 / 2 > (B + 2 + Kn (a + k)) log 2, and E / 4 ≤ E log 2 / 2
  have hE' : 2 * ((B : ℝ) + 2 + Kn * (a + k)) < E := by exact_mod_cast hE
  have hEL : ((B : ℝ) + 2 + Kn * (a + k)) * L2 < E * L2 / 2 := by nlinarith
  have hE4 : (E : ℝ) / 4 ≤ E * L2 / 2 := by nlinarith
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

/-- For values below `2^64`: Matveev's exponent is below `2^56`. -/
theorem matveevK_64 : matveevK 64 ≤ ((2 ^ 56 : ℕ) : ℝ) := by
  calc matveevK 64 ≤ 1.4 * 30 ^ 6 * 142 * ((64 : ℕ) : ℝ) ^ 3 := matveevK_le 64
    _ ≤ ((2 ^ 56 : ℕ) : ℝ) := by norm_num

set_option maxRecDepth 20000 in
/-- **The decoder for values below `2^64` and level-1 exponents `z ≥ 73`**, from Matveev's
theorem: the threshold is `E₀ = 2 (66 + 2^56 · 66) + 1 < 2^64`. (Lean's elaborator needs a
deeper recursion limit to match the numerals; the proof is the same.) -/
noncomputable def decoder64 (hM : MatveevRational) : SlotDecoder 64 73 where
  f := matveevF 64
  hf := linFormBound_of_matveev hM (by norm_num)
  hfa := matveevF_antitone (by norm_num)
  E₀ := 2 * (64 + 2 + 2 ^ 56 * (8 + 58)) + 1
  hE₀B := by norm_num
  hE₀ := by
    intro E hE
    have h1 : 1 ≤ 64 := by norm_num
    have ha : 2 * 64 + 3 ≤ 2 ^ 8 := by norm_num
    have hk : 4 * 2 ^ 56 ≤ 2 ^ 58 := by norm_num
    exact matveev_threshold h1 matveevK_64 ha hk E (by omega)
  hz := by norm_num
  hzB := by norm_num
  hsep := by norm_num

end PtpLean
