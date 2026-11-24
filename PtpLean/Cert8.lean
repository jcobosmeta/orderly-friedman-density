/-
# Base 8: the counts as a hypothesis, everything after them checked

Base 8 (pattern `357…`, pieces of up to 7 digits, values below `2^64`) through the nested slot
encoding. The value sets themselves are not certified here: the hypothesis `Base8Counts` states
that the pieces make at least the counts of `Cert8/Tables.lean` of suitable values (computed by
`ptp/orderly_check.py` in the main repository, pairs by the tag rule). Everything after that is
checked: the table of level counts `T8` and its `y` options (one entry at a time, by the
kernel, in the small modules put together by `Cert8/All.lean`), the growth step at
`μ = 1601/200 > 8`, the window, and (`growth8`) the bound `c₈ μ^n` on the distinct values.
-/
import PtpLean.Cert8.All

namespace PtpLean
open Cert8 SlotCert NestCert

/-- **The base-8 counts (hypothesis).** The pieces of `357…` make sets of values with everything a
nested certificate needs (`NestCert`: `x` radical-free in `[2, 2^64)`, `u` in `[2, 2^64)`, nonzero
`y` with `|y| < 2^64`, level-1 exponents `z` in `[73, 2^64)`, each value of a phase belonging to
one length only, and pairs `(x, U)` with `x ∤ U`), at least as many as the tables say. -/
def Base8Counts : Prop :=
  ∃ C : NestCert 8 pat8, C.B = 64 ∧ C.Bz = 64 ∧ C.zmin = 73 ∧
    (∀ h L1 L, K8.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % 3) L).card) ∧
    (∀ h L1 g Lu, K8.w h L1 g Lu ≤ (C.W h L1 g Lu).card) ∧
    (∀ g Ly, K8.yc g Ly ≤ (C.Y g Ly).card)

/-! ### Decoding 64-bit values, nested -/

set_option maxRecDepth 20000 in
/-- Matveev's theorem decodes 64-bit values with level-1 exponents from 73 and a `y` up to half
the exponent: the threshold is `4 (3 + 2^56 · 67) + 1 < 2^73`. -/
noncomputable def nestDecoder64 (hM : MatveevRational) : NestDecoder 64 73 where
  f := matveevF 64
  hf := linFormBound_of_matveev hM (by norm_num)
  hfa := matveevF_antitone (by norm_num)
  Eth := 4 * (3 + 2 ^ 56 * (8 + 59)) + 1
  hthr := by
    intro T E hT hE
    have h1 : 1 ≤ 64 := by norm_num
    have ha : 2 * 64 + 3 ≤ 2 ^ 8 := by norm_num
    have hk : 8 * 2 ^ 56 ≤ 2 ^ 59 := by norm_num
    exact matveev_threshold_half h1 matveevK_64 ha hk hT (by omega)
  hz := by norm_num
  hzB := by norm_num

theorem levelsOk8 {C : NestCert 8 pat8} (hB : C.B = 64) (hBz : C.Bz = 64) (hz : C.zmin = 73) :
    C.LevelsOk where
  hB := by rw [hB]; norm_num
  h1 := by rw [hB, hBz, hz]; norm_num
  hz := by rw [hB, hz]; norm_num
  hBz := by rw [hB, hz]; norm_num

/-- The decoder, for a certificate whose bounds are the base-8 ones. -/
noncomputable def decoder8 (hM : MatveevRational) {C : NestCert 8 pat8} (hB : C.B = 64)
    (hz : C.zmin = 73) : NestDecoder C.B C.zmin := by
  rw [hB, hz]; exact nestDecoder64 hM

/-! ### The checks, assembled -/

/-- The table of level counts is below one step of the recursion on itself. -/
theorem T8_loc : ∀ ℓ h n, T8f ℓ h n ≤ locB 3 7 7 K8 T8f ℓ h n := fun ℓ h n =>
  (T8_all ℓ h n).trans (locBY_le_locB 3 7 7 K8 T8f Y8f Y8_all ℓ h n)

theorem K8r_yc : ∀ g Ly, K8r.yc g Ly ≤ (renewK 6 K8 T8f).yc g Ly := by
  intro g Ly
  by_cases h0 : Ly = 0
  · simp [K8r, renewK, h0]
  · simp only [K8r, renewK, h0, ↓reduceIte]
    have := Y8_all 5 g Ly
    rwa [sum_range_list] at this

theorem window8 : ∀ n < 7 + 7 + 40 + 1, ∀ h < 3,
    1 ≤ dpCount3 3 7 7 40 K8r h (n08 + n) := by
  intro n hn h hh
  have hr := DP8_range
  refine le_trans (DP8_win n hn h hh) ?_
  exact table_le_dpCount3 K8r DP8f (n08 + 54) (fun m hm h' hh' => DP8_all m (by omega) h' hh')
    (n08 + n) (by omega) h hh

/-! ### Growth -/

/-- The constant of the base-8 growth bound. -/
noncomputable def c8 : ℚ := 1 / ((1601 / 200 : ℚ) ^ (n08 + (7 + 7 + 40)) * (1000000 + 1))

theorem c8_pos : 0 < c8 := by unfold c8; positivity

/-- **Base 8: growth at rate `1601/200 > 8`**, given Matveev's theorem and the counts: the
`n ≥ n08` digits of `357…` from phase `h` make at least `c₈ (1601/200)^n` distinct values (of the
nested levels above 6), each made by those digits. -/
theorem growth8 (hM : MatveevRational) {C : NestCert 8 pat8} (hB : C.B = 64) (hBz : C.Bz = 64)
    (hz : C.zmin = 73)
    (hbase : ∀ h L1 L, K8.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % 3) L).card)
    (hw : ∀ h L1 g Lu, K8.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
    (hy : ∀ g Ly, K8.yc g Ly ≤ (C.Y g Ly).card) :
    ∀ n, n08 ≤ n → ∀ h < 3, c8 * (1601 / 200 : ℚ) ^ n ≤ (C.highVals 6 (n + 1) h n).card := by
  intro n hn h hh
  have hg := nest_growth_of_checks (C := C) (levelsOk8 hB hBz hz) (decoder8 hM hB hz) K8
    hbase hw hy 6 7 7 40 T8f T8_loc K8r (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) K8r_yc
    (by decide) 1601 200 (by norm_num) (by norm_num) vt8 1000000
    vt8_le step8 n08 window8 n hn h hh
  have hv : (1 : ℚ) ≤ get2 vt8 h ((h + n) % 3) := by
    exact_mod_cast vt8_pos h hh _ (Nat.mod_lt _ (by norm_num))
  have hc : 0 ≤ c8 * (1601 / 200 : ℚ) ^ n := by have := c8_pos; positivity
  calc c8 * (1601 / 200 : ℚ) ^ n ≤ c8 * (1601 / 200 : ℚ) ^ n * get2 vt8 h ((h + n) % 3) :=
        le_mul_of_one_le_right hc hv
    _ ≤ _ := by
        have : ((1601 : ℕ) : ℚ) / ((200 : ℕ) : ℚ) = 1601 / 200 := by norm_num
        rw [this] at hg
        push_cast at hg
        exact hg

end PtpLean
