/-
# Base 9: the counts as a hypothesis, everything after them checked

Base 9 (pattern `357…`, pieces of up to 10 digits, values below `2^4096`, level-1 exponents `z` in
`[4097, 2^4001)`, no slots at level 1) through the nested slot encoding. The value sets themselves
are not certified here: the hypothesis `Base9Counts` states that the pieces make at least the
counts of `Cert9/Tables.lean` of suitable values (from the main repository's certificate
`certificate_b9_357.json`, computed by fingerprints in `ptp/orderly_big.py`). Everything after that
is checked: the table of level counts `T9` and its `y` options (one entry at a time, by the
kernel), the growth step at `μ = 9001/1000 > 9`, the window, and (`growth9`) the bound `c₉ μ^n` on
the distinct values. Nested `y` reach 72 digits: at rate 9 the long ones carry much of the growth.
-/
import PtpLean.Cert9.All

namespace PtpLean
open Cert9 SlotCert NestCert

/-- **The base-9 counts (hypothesis).** The pieces of `357…` make sets of values with everything a
nested certificate needs (`NestCert`: `x` radical-free in `[2, 2^4096)`, `u` in `[2, 2^4096)`,
nonzero `y` with `|y| < 2^4096`, level-1 exponents `z` in `[4097, 2^4001)`, each value of a phase
belonging to one length only, and pairs `(x, U)` with `x ∤ U`), at least as many as the tables
say. -/
def Base9Counts : Prop :=
  ∃ C : NestCert 9 pat9, C.B = 4096 ∧ C.Bz = 4001 ∧ C.zmin = 4097 ∧
    (∀ h L1 L, K9.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % 3) L).card) ∧
    (∀ h L1 g Lu, K9.w h L1 g Lu ≤ (C.W h L1 g Lu).card) ∧
    (∀ g Ly, K9.yc g Ly ≤ (C.Y g Ly).card)

/-! ### Decoding 4096-bit values, nested -/

theorem matveevK_4096 : matveevK 4096 ≤ ((2 ^ 74 : ℕ) : ℝ) := by
  calc matveevK 4096 ≤ 1.4 * 30 ^ 6 * 142 * ((4096 : ℕ) : ℝ) ^ 3 := matveevK_le 4096
    _ ≤ ((2 ^ 74 : ℕ) : ℝ) := by norm_num

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 8192 in
/-- Matveev's theorem decodes 4096-bit values with level-1 exponents from 4097 and a `y` up to
half the exponent: the threshold is `4 (3 + 2^74 · 91) + 1`, far below `2^4097`. -/
noncomputable def nestDecoder4096 (hM : MatveevRational) : NestDecoder 4096 4097 where
  f := matveevF 4096
  hf := linFormBound_of_matveev hM (by norm_num)
  hfa := matveevF_antitone (by norm_num)
  Eth := 4 * (3 + 2 ^ 74 * (14 + 77)) + 1
  hthr := by
    intro T E hT hE
    have h1 : 1 ≤ 4096 := by norm_num
    have ha : 2 * 4096 + 3 ≤ 2 ^ 14 := by norm_num
    have hk : 8 * 2 ^ 74 ≤ 2 ^ 77 := by norm_num
    exact matveev_threshold_half h1 matveevK_4096 ha hk hT (by omega)
  hz := by norm_num
  hzB := by norm_num

set_option exponentiation.threshold 8192 in
theorem levelsOk9 {C : NestCert 9 pat9} (hB : C.B = 4096) (hBz : C.Bz = 4001)
    (hz : C.zmin = 4097) : C.LevelsOk where
  hB := by rw [hB]; norm_num
  h1 := by rw [hB, hBz, hz]; norm_num
  hz := by rw [hB, hz]; norm_num
  hBz := by rw [hB, hz]; norm_num

/-- The decoder, for a certificate whose bounds are the base-9 ones. -/
noncomputable def decoder9 (hM : MatveevRational) {C : NestCert 9 pat9} (hB : C.B = 4096)
    (hz : C.zmin = 4097) : NestDecoder C.B C.zmin := by
  rw [hB, hz]; exact nestDecoder4096 hM

/-! ### The checks, assembled -/

/-- The table of level counts is below one step of the recursion on itself. -/
theorem T9_loc : ∀ ℓ h n, T9f ℓ h n ≤ locB 3 10 10 K9 T9f ℓ h n := fun ℓ h n =>
  (T9_all ℓ h n).trans (locBY_le_locB 3 10 10 K9 T9f Y9f Y9_all ℓ h n)

theorem K9r_yc : ∀ g Ly, K9r.yc g Ly ≤ (renewK 8 K9 T9f).yc g Ly := by
  intro g Ly
  by_cases h0 : Ly = 0
  · simp [K9r, renewK, h0]
  · simp only [K9r, renewK, h0, ↓reduceIte]
    have := Y9_all 7 g Ly
    rwa [sum_range_list] at this

theorem window9 : ∀ n < 10 + 10 + 72 + 1, ∀ h < 3,
    1 ≤ dpCount3 3 10 10 72 K9r h (n09 + n) := by
  intro n hn h hh
  have hr := DP9_range
  refine le_trans (DP9_win n hn h hh) ?_
  exact table_le_dpCount3 K9r DP9f (n09 + 92) (fun m hm h' hh' => DP9_all m (by omega) h' hh')
    (n09 + n) (by omega) h hh

/-! ### Growth -/

/-- The constant of the base-9 growth bound. -/
noncomputable def c9 : ℚ := 1 / ((9001 / 1000 : ℚ) ^ (n09 + (10 + 10 + 72)) * (1000000 + 1))

theorem c9_pos : 0 < c9 := by unfold c9; positivity

/-- **Base 9: growth at rate `9001/1000 > 9`**, given Matveev's theorem and the counts: the
`n ≥ n09` digits of `357…` from phase `h` make at least `c₉ (9001/1000)^n` distinct values (of
the nested levels above 8), each made by those digits. -/
theorem growth9 (hM : MatveevRational) {C : NestCert 9 pat9} (hB : C.B = 4096)
    (hBz : C.Bz = 4001) (hz : C.zmin = 4097)
    (hbase : ∀ h L1 L, K9.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % 3) L).card)
    (hw : ∀ h L1 g Lu, K9.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
    (hy : ∀ g Ly, K9.yc g Ly ≤ (C.Y g Ly).card) :
    ∀ n, n09 ≤ n → ∀ h < 3, c9 * (9001 / 1000 : ℚ) ^ n ≤ (C.highVals 8 (n + 1) h n).card := by
  intro n hn h hh
  have hg := nest_growth_of_checks (C := C) (levelsOk9 hB hBz hz) (decoder9 hM hB hz) K9
    hbase hw hy 8 10 10 72 T9f T9_loc K9r (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) K9r_yc
    (by decide) 9001 1000 (by norm_num) (by norm_num) vt9 1000000
    vt9_le step9 n09 window9 n hn h hh
  have hv : (1 : ℚ) ≤ get2 vt9 h ((h + n) % 3) := by
    exact_mod_cast vt9_pos h hh _ (Nat.mod_lt _ (by norm_num))
  have hc : 0 ≤ c9 * (9001 / 1000 : ℚ) ^ n := by have := c9_pos; positivity
  calc c9 * (9001 / 1000 : ℚ) ^ n ≤ c9 * (9001 / 1000 : ℚ) ^ n * get2 vt9 h ((h + n) % 3) :=
        le_mul_of_one_le_right hc hv
    _ ≤ _ := by
        have : ((9001 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) = 9001 / 1000 := by norm_num
        rw [this] at hg
        push_cast at hg
        exact hg

end PtpLean
