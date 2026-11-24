/-
# Levels: decoding with a large `y`, and levels separated by size

With nested sums the slot `y` can hold another encoded value, with a sign, so it is no longer
below `2^B`: at level `h + 1` it can be as large as the level-`h` values themselves. The paper
(Section 4.4, Appendix A) handles this with levels separated by size:

* `decode_sums_T`: the sums step of the decoding lemma with `|y| < 2^T` for any `T`, not only `B`;
  the threshold condition is the same with `T` in place of `B`.
* `matveev_threshold_half`: Matveev's bound beats `2^(T+2) / 2^E` whenever `T ≤ E/2 + 1` and `E` is
  past an explicit threshold, so a `y` up to `2^(E/2)` still decodes.
* `level_step`: the size bounds behind levels. If `E ∈ [a, b]` with `b ≤ 2^(a/2)`, then every
  `U x^E + Y` with `U, x < 2^B` and `|Y| ≤ b` lies in `[2^(a-1), 2^(B b + B + 2)]`, and the new
  bounds satisfy the same condition. So level `h + 1` lies above level `h`, and a value's level can
  be read off its size.

These are the pieces the nested slot encoding of bases 8 and 9 (and the contexts of base 10) need.
-/
import PtpLean.Threshold

namespace PtpLean

/-! ### Decoding sums with a large `y` -/

/-- The larger exponent is at most `B (E + 1) + 1` when `x'^E' u'` exceeds `x^E u` by at most
`x^E u` itself. -/
theorem exp_le_of_close' {B x x' u u' E E' D : ℕ} (hx : 1 ≤ x) (hxB : x < 2 ^ B) (huB : u < 2 ^ B)
    (hx' : 2 ≤ x') (hu' : 1 ≤ u') (hD : D ≤ x ^ E * u)
    (hclose : x' ^ E' * u' ≤ x ^ E * u + D) : E' ≤ B * (E + 1) + 1 := by
  have h1 : 2 ^ E' ≤ x' ^ E' * u' :=
    le_trans (Nat.pow_le_pow_left hx' E') (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : x ^ E * u < 2 ^ (B * (E + 1)) := by
    have hxE : 0 < x ^ E := pow_pos (by omega) E
    calc x ^ E * u < x ^ E * 2 ^ B := by nlinarith
      _ ≤ (2 ^ B) ^ E * 2 ^ B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxB.le E)
      _ = 2 ^ (B * (E + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ]
  have h3 : 2 ^ E' < 2 ^ (B * (E + 1) + 1) := by rw [pow_succ]; omega
  by_contra hgt
  have : 2 ^ (B * (E + 1) + 1) ≤ 2 ^ E' := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Decoding, sums, with `|y| < 2^T`.** With a lower bound `f` (decreasing) that beats
`2^(T+2) / 2^E` for every `E ≥ E₀`, `x^E u + y = x'^E' u' + y'` with `|y|, |y'| < 2^T` and
`E, E' ≥ E₀ ≥ T + 1` forces `x^E u = x'^E' u'`. (`decode_sums` is the case `T = B`.) -/
theorem decode_sums_T {B T : ℕ} {f : ℕ → ℝ} (hf : LinFormBound B f) (hfa : Antitone f) {E₀ : ℕ}
    (hE₀T : T + 1 ≤ E₀)
    (hE₀ : ∀ E, E₀ ≤ E → (2 : ℝ) ^ (T + 2) / 2 ^ E < f (B * (E + 1) + 1))
    {x x' u u' E E' : ℕ} {y y' : ℤ}
    (hx : 2 ≤ x) (hx' : 2 ≤ x') (hxB : x < 2 ^ B) (hx'B : x' < 2 ^ B)
    (hu : 1 ≤ u) (hu' : 1 ≤ u') (huB : u < 2 ^ B) (hu'B : u' < 2 ^ B)
    (hy : |y| < 2 ^ T) (hy' : |y'| < 2 ^ T) (hE : E₀ ≤ E) (hE' : E₀ ≤ E')
    (h : ((x ^ E * u : ℕ) : ℤ) + y = ((x' ^ E' * u' : ℕ) : ℤ) + y') :
    x ^ E * u = x' ^ E' * u' := by
  by_contra hne
  set P := x ^ E * u with hPdef
  set P' := x' ^ E' * u' with hP'def
  have hdiff : |(P : ℤ) - P'| < 2 ^ (T + 1) := by
    have : (P : ℤ) - P' = y' - y := by linarith
    rw [this, pow_succ]
    calc |y' - y| ≤ |y'| + |y| := abs_sub _ _
      _ < 2 ^ T * 2 := by linarith
  have hP2 : 2 ^ E ≤ P := le_trans (Nat.pow_le_pow_left hx E) (Nat.le_mul_of_pos_right _ hu)
  have hP'2 : 2 ^ E' ≤ P' :=
    le_trans (Nat.pow_le_pow_left hx' E') (Nat.le_mul_of_pos_right _ hu')
  have hPT : 2 ^ (T + 1) ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hP2
  have hP'T : 2 ^ (T + 1) ≤ P' := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hP'2
  have hclose1 : P' ≤ P + 2 ^ (T + 1) := by
    have := (abs_lt.mp hdiff).1
    have : (P' : ℤ) ≤ P + 2 ^ (T + 1) := by linarith
    exact_mod_cast this
  have hclose2 : P ≤ P' + 2 ^ (T + 1) := by
    have := (abs_lt.mp hdiff).2
    have : (P : ℤ) ≤ P' + 2 ^ (T + 1) := by linarith
    exact_mod_cast this
  set m := min E E' with hm
  have hmE₀ : E₀ ≤ m := le_min hE hE'
  have hmax : max E E' ≤ B * (m + 1) + 1 := by
    rcases le_total E E' with hEE | hEE
    · rw [max_eq_right hEE, hm, min_eq_left hEE]
      exact exp_le_of_close' (by omega) hxB huB hx' hu' hPT hclose1
    · rw [max_eq_left hEE, hm, min_eq_right hEE]
      exact exp_le_of_close' (by omega) hx'B hu'B hx hu hP'T hclose2
  have hPR : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP'R : (0 : ℝ) < P' := by exact_mod_cast (show 0 < P' by omega)
  have hform := linForm_eq (x := x) (x' := x') (u := u) (u' := u') (E := E) (E' := E')
    (by omega) (by omega) hu hu'
  have hne0 : linForm x x' u u' E E' ≠ 0 := by
    rw [hform]
    intro h0
    have : (P' : ℝ) = P := Real.log_injOn_pos (Set.mem_Ioi.mpr hP'R) (Set.mem_Ioi.mpr hPR)
      (by linarith)
    exact hne (by exact_mod_cast this.symm)
  have hmin : (2 : ℝ) ^ m ≤ min (P : ℝ) P' := by
    apply le_min
    · have : 2 ^ m ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)) hP2
      exact_mod_cast this
    · have : 2 ^ m ≤ P' := le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) hP'2
      exact_mod_cast this
  have hupper : |linForm x x' u u' E E'| < (2 : ℝ) ^ (T + 2) / 2 ^ m := by
    rw [hform]
    have hd : |(P' : ℝ) - P| < 2 ^ (T + 1) := by
      have : |((P : ℤ) - P' : ℤ)| < 2 ^ (T + 1) := hdiff
      rw [abs_sub_comm] at this
      exact_mod_cast this
    calc |Real.log (P' : ℝ) - Real.log P| ≤ |(P' : ℝ) - P| / min (P' : ℝ) P :=
          abs_log_sub_log_le hP'R hPR
      _ ≤ |(P' : ℝ) - P| / 2 ^ m := by
          rw [min_comm]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin
      _ < 2 ^ (T + 2) / 2 ^ m := by
          apply div_lt_div_of_pos_right _ (by positivity)
          calc |(P' : ℝ) - P| < 2 ^ (T + 1) := hd
            _ < 2 ^ (T + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hlow := hf x x' u u' E E' hx hxB hx' hx'B hu huB hu' hu'B hne0
  have := hfa hmax
  have := hE₀ m hmE₀
  linarith

/-! ### Matveev against a `y` up to `2^(E/2)` -/

/-- **The threshold with half the exponent.** If `K ≤ Kn`, `2B + 3 ≤ 2^a` and `8 Kn ≤ 2^k`, then
for every `E > 4 (3 + Kn (a + k))` and every `T` with `2 T ≤ E + 2`, Matveev's bound beats
`2^(T+2) / 2^E`. -/
theorem matveev_threshold_half {B Kn a k : ℕ} (hB : 1 ≤ B) (hK : matveevK B ≤ Kn)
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

/-! ### Levels separated by size -/

/-- **One level up.** If `B ≥ 1`, `E ∈ [a, b]`, `1 ≤ U < 2^B`, `2 ≤ x < 2^B` and `|Y| ≤ b < 2^(a-1)`, then
`U x^E + Y` lies in `[2^(a-1), 2^(B b + B + 2)]`. -/
theorem level_step {B a b E U x : ℕ} {Y : ℤ} (hB : 1 ≤ B) (ha : 1 ≤ a) (hEa : a ≤ E) (hEb : E ≤ b)
    (hU : 1 ≤ U) (hUB : U < 2 ^ B) (hx : 2 ≤ x) (hxB : x < 2 ^ B) (hY : |Y| ≤ b)
    (hb : b < 2 ^ (a - 1)) :
    (2 : ℤ) ^ (a - 1) ≤ ((U * x ^ E : ℕ) : ℤ) + Y ∧
      ((U * x ^ E : ℕ) : ℤ) + Y ≤ 2 ^ (B * b + B + 2) := by
  have hxE : 2 ^ E ≤ x ^ E := Nat.pow_le_pow_left hx E
  have h2a : 2 ^ a ≤ U * x ^ E :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hEa) (le_trans hxE (Nat.le_mul_of_pos_left _ hU))
  have hsplit : (2 : ℕ) ^ a = 2 ^ (a - 1) + 2 ^ (a - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have hYabs := abs_le.mp hY
  constructor
  · have : ((2 ^ a : ℕ) : ℤ) ≤ ((U * x ^ E : ℕ) : ℤ) := by exact_mod_cast h2a
    have hb' : (b : ℤ) < 2 ^ (a - 1) := by exact_mod_cast hb
    rw [hsplit] at this; push_cast at this ⊢
    linarith
  · have hxE' : x ^ E ≤ (2 ^ B) ^ b :=
      le_trans (Nat.pow_le_pow_left hxB.le E) (Nat.pow_le_pow_right (by positivity) hEb)
    have hUx : U * x ^ E ≤ 2 ^ (B * b + B) := by
      calc U * x ^ E ≤ 2 ^ B * (2 ^ B) ^ b := Nat.mul_le_mul hUB.le hxE'
        _ = 2 ^ (B * b + B) := by rw [← pow_mul, ← pow_add]; ring_nf
    have hb2 : b ≤ 2 ^ (B * b + B) := by
      have : b < 2 ^ b := Nat.lt_two_pow_self
      have hbB : b ≤ B * b := Nat.le_mul_of_pos_left b (by omega)
      exact le_trans this.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 2 ^ (B * b + B) + 2 ^ (B * b + B) ≤ 2 ^ (B * b + B + 2) := by
      rw [pow_add 2 (B * b + B) 2]; omega
    have : ((U * x ^ E : ℕ) : ℤ) + Y ≤ ((2 ^ (B * b + B) + 2 ^ (B * b + B) : ℕ) : ℤ) := by
      push_cast
      have : ((U * x ^ E : ℕ) : ℤ) ≤ 2 ^ (B * b + B) := by exact_mod_cast hUx
      have : (b : ℤ) ≤ 2 ^ (B * b + B) := by exact_mod_cast hb2
      linarith
    calc ((U * x ^ E : ℕ) : ℤ) + Y ≤ ((2 ^ (B * b + B) + 2 ^ (B * b + B) : ℕ) : ℤ) := this
      _ ≤ 2 ^ (B * b + B + 2) := by exact_mod_cast h4

/-- The next level's bounds keep the separation. The level-`h` range is `[a, 2^b]` with
`b ≤ 2^(a/2)`; the next range is `[2^(a-1), 2^b']` with `b' = B b + B + 2`, and the separation
for it (`b' ≤ 2^(a-1) / 2`, the exponent form of `2^b' ≤ 2^(2^(a-1)/2)`) holds once `a` is large
enough: `B 2^(a/2) + B + 2 ≤ 2^(a-1) / 2`. -/
theorem level_sep {B a b : ℕ} (hb : b ≤ 2 ^ (a / 2))
    (hbig : B * 2 ^ (a / 2) + B + 2 ≤ 2 ^ (a - 1) / 2) :
    B * b + B + 2 ≤ 2 ^ (a - 1) / 2 := by
  have : B * b ≤ B * 2 ^ (a / 2) := Nat.mul_le_mul_left B hb
  omega

end PtpLean
