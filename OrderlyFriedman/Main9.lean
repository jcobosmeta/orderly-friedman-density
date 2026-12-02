/-
# Orderly Friedman numbers have density 1 in base 9 (given Matveev's theorem and the counts)

The three steps of `Main6.lean`, with the nested slot encoding:

* `Cert9`: given the counts (`Base9Counts`), runs of `357…` have at least `c₉ (9001/1000)^n`
  distinct values (`growth9`), each made by the run's digits;
* `Infix`: a window of copies of `357` (value `σ = 295`), followed by `k` digits, makes a term
  whenever the last copies of the window make `k`;
* `Positions`: enough such positions `k` give density 1.

`base9_windows` is the asymptotic step: `9001/1000 > 9`, so with `ρ = (9001/9000)^3 > 1` the
values of `c` copies beat `9^(3c)` by `ρ^c`, which outgrows the window's polynomial overhead.
-/
import OrderlyFriedman.Cert9
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrderlyFriedman
open Cert9 SlotCert NestCert

theorem chunkValue_pat9 : Expr.chunkValue 9 pat9 = 295 := by decide

section

variable (hM : MatveevRational) {C : NestCert 9 pat9} (hB : C.B = 4096) (hBz : C.Bz = 4001)
  (hz : C.zmin = 4097)
  (hbase : ∀ h L1 L, K9.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % 3) L).card)
  (hw : ∀ h L1 g Lu, K9.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
  (hy : ∀ g Ly, K9.yc g Ly ≤ (C.Y g Ly).card)

include hM hB hBz hz hbase hw hy

/-- The growth bound in `ℝ`. -/
theorem growth9_real (n : ℕ) (hn : n09 ≤ n) :
    (c9 : ℝ) * (9001 / 1000 : ℝ) ^ n ≤ (C.highVals 8 (n + 1) 0 n).card := by
  have := growth9 hM hB hBz hz hbase hw hy n hn 0 (by norm_num)
  have h' : ((c9 * (9001 / 1000 : ℚ) ^ n : ℚ) : ℝ) ≤ (((C.highVals 8 (n + 1) 0 n).card : ℚ) : ℝ) :=
    Rat.cast_le.mpr this
  push_cast at h'
  exact h'

/-- The asymptotic step for base 9. With `r = 295^(295 j)` copies in the window, of which the
last `c` make `k`: `9^(3r+1) · 3r ≤ ε · #values(c copies)`, because `9^(3r+1) ≤ 9^(3c) 9^178 r`
(`9^(6j) ≤ r`), `r ≤ 2c`, and `c² / ρ^c → 0`. -/
theorem base9_windows (ε : ℝ) (hε : 0 < ε) : ∃ j c : ℕ, 1 ≤ j ∧
    n09 ≤ 3 * c ∧ infixOverhead 9 3 j + c = 295 ^ (j * 295) ∧
    (9 : ℝ) ^ (3 * (infixOverhead 9 3 j + c) + 1) * ((3 * (infixOverhead 9 3 j + c) : ℕ) : ℝ) ≤
      ε * (C.highVals 8 (3 * c + 1) 0 (3 * c)).card := by
  obtain ⟨L, hL, hLpos⟩ : ∃ L : ℝ, L = 9 ^ 178 ∧ 0 < L := ⟨_, rfl, pow_pos (by norm_num) _⟩
  obtain ⟨κ, hκ, hκpos⟩ : ∃ κ : ℝ, κ = (c9 : ℝ) ∧ 0 < κ :=
    ⟨_, rfl, by exact_mod_cast c9_pos⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (9001 / 9000) ^ 3 := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := by rw [hρ]; norm_num
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Cc, hC⟩ : ∃ Cc : ℝ, Cc = 12 * L := ⟨_, rfl⟩
  have hCpos : 0 < Cc := by rw [hC]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hρ1
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show 0 < ε * κ / Cc by positivity)))
  obtain ⟨j, hj⟩ : ∃ j, j = Q0 + n09 + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 295 ^ (j * 295) := ⟨_, rfl⟩
  have hrj : 295 * j < r := by
    rw [hr, mul_comm j]
    exact Nat.lt_pow_self (by norm_num)
  have hov : infixOverhead 9 3 j = 59 + 2 * j := by unfold infixOverhead; omega
  obtain ⟨c, hc⟩ : ∃ c, c = r - (59 + 2 * j) := ⟨_, rfl⟩
  refine ⟨j, c, by omega, by omega, by rw [hov, ← hr]; omega, ?_⟩
  rw [hov, show 59 + 2 * j + c = r by omega]
  have hcQ : Q0 ≤ c := by omega
  have hr2c : r ≤ 2 * c := by omega
  have h99 : 9 ^ (6 * j) ≤ r := by
    rw [hr]
    calc 9 ^ (6 * j) ≤ 295 ^ (6 * j) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 295 ^ (j * 295) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgrow := growth9_real hM hB hBz hz hbase hw hy (3 * c) (by omega)
  rw [← hκ] at hgrow
  have h132 : (9001 / 1000 : ℝ) ^ (3 * c) = (9 : ℝ) ^ (3 * c) * ρ ^ c := by
    rw [hρ, ← pow_mul, ← mul_pow]; norm_num
  have hQ : Cc * (c : ℝ) ^ 2 < ε * κ * ρ ^ c := by
    have := hQ0 c hcQ
    rw [div_lt_div_iff₀ (pow_pos hρ0 _) hCpos] at this
    linarith
  have h99R : (9 : ℝ) ^ (6 * j) ≤ r := by exact_mod_cast h99
  have hsplit : (9 : ℝ) ^ (3 * r + 1) = (9 : ℝ) ^ (3 * c) * (L * 9 ^ (6 * j)) := by
    rw [hL, ← pow_add, ← pow_add]; congr 1; omega
  have hrR : (r : ℝ) ≤ 2 * c := by exact_mod_cast hr2c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h9c : (0 : ℝ) < (9 : ℝ) ^ (3 * c) := by positivity
  calc (9 : ℝ) ^ (3 * r + 1) * ((3 * r : ℕ) : ℝ)
      = (9 : ℝ) ^ (3 * c) * (L * 9 ^ (6 * j) * (3 * r)) := by rw [hsplit]; push_cast; ring
    _ ≤ (9 : ℝ) ^ (3 * c) * (L * r * (3 * r)) := by gcongr
    _ = (9 : ℝ) ^ (3 * c) * (3 * L * (r : ℝ) ^ 2) := by ring
    _ ≤ (9 : ℝ) ^ (3 * c) * (3 * L * (2 * c) ^ 2) := by gcongr
    _ = (9 : ℝ) ^ (3 * c) * (Cc * (c : ℝ) ^ 2) := by rw [hC]; ring
    _ ≤ (9 : ℝ) ^ (3 * c) * (ε * κ * ρ ^ c) := by gcongr
    _ = ε * (κ * (9001 / 1000 : ℝ) ^ (3 * c)) := by rw [h132]; ring
    _ ≤ ε * (C.highVals 8 (3 * c + 1) 0 (3 * c)).card := by gcongr

end

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 9**, given
Matveev's theorem (`MatveevRational`) and the base-9 counts (`Base9Counts`), both hypotheses. -/
theorem orderlyFriedman_density_one_base9 (hM : MatveevRational) (hC : Base9Counts) :
    HasDensityOne (OrderlyFriedman 9) := by
  obtain ⟨C, hB, hBz, hz, hbase, hw, hy⟩ := hC
  refine hasDensityOne_of_windows (b := 9) (by norm_num) fun ε hε => ?_
  obtain ⟨j, c, hj, hc, hr, hbig⟩ := base9_windows hM hB hBz hz hbase hw hy ε hε
  have hlen : (rep pat9 (infixOverhead 9 3 j + c)).length = 3 * (infixOverhead 9 3 j + c) := by
    rw [length_rep]; rfl
  refine ⟨rep pat9 (infixOverhead 9 3 j + c), C.highVals 8 (3 * c + 1) 0 (3 * c), ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp [infixOverhead] at this
  · intro d hd
    have := mem_rep hd
    simp only [pat9, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [hlen]; exact hbig
  · intro k hk x t N hx ht hN
    obtain ⟨hkm, hk2⟩ := C.highVals_makes (levelsOk9 hB hBz hz) hk
    have hkm' : Makes 9 (rep pat9 c) k := by
      rw [← piece_zero_mul]
      exact hkm
    have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk2
    refine orderlyFriedman_infix (S := pat9) (j := j) (c := c) (by norm_num) (by simp [pat9])
      (by simp [pat9]) ?_ hj (by rw [chunkValue_pat9]; exact hr) hk1 hkm' hx ht hN
    intro d hd
    simp only [pat9, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega

end OrderlyFriedman
