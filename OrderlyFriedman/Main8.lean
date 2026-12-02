/-
# Orderly Friedman numbers have density 1 in base 8 (given Matveev's theorem and the counts)

The three steps of `Main6.lean`, with the nested slot encoding:

* `Cert8`: given the counts (`Base8Counts`), runs of `357…` have at least `c₈ (1601/200)^n`
  distinct values (`growth8`), each made by the run's digits;
* `Infix`: a window of copies of `357` (value `σ = 239`), followed by `k` digits, makes a term
  whenever the last copies of the window make `k`;
* `Positions`: enough such positions `k` give density 1.

`base8_windows` is the asymptotic step: `1601/200 > 8`, so with `ρ = (1601/1600)^3 > 1` the
values of `c` copies beat `8^(3c)` by `ρ^c`, which outgrows the window's polynomial overhead.
-/
import OrderlyFriedman.Cert8
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrderlyFriedman
open Cert8 SlotCert NestCert

theorem chunkValue_pat8 : Expr.chunkValue 8 pat8 = 239 := by decide

section

variable (hM : MatveevRational) {C : NestCert 8 pat8} (hB : C.B = 64) (hBz : C.Bz = 64)
  (hz : C.zmin = 73)
  (hbase : ∀ h L1 L, K8.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % 3) L).card)
  (hw : ∀ h L1 g Lu, K8.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
  (hy : ∀ g Ly, K8.yc g Ly ≤ (C.Y g Ly).card)

include hM hB hBz hz hbase hw hy

/-- The growth bound in `ℝ`. -/
theorem growth8_real (n : ℕ) (hn : n08 ≤ n) :
    (c8 : ℝ) * (1601 / 200 : ℝ) ^ n ≤ (C.highVals 6 (n + 1) 0 n).card := by
  have := growth8 hM hB hBz hz hbase hw hy n hn 0 (by norm_num)
  have h' : ((c8 * (1601 / 200 : ℚ) ^ n : ℚ) : ℝ) ≤ (((C.highVals 6 (n + 1) 0 n).card : ℚ) : ℝ) :=
    Rat.cast_le.mpr this
  push_cast at h'
  exact h'

/-- The asymptotic step for base 8. With `r = 239^(239 j)` copies in the window, of which the
last `c` make `k`: `8^(3r+1) · 3r ≤ ε · #values(c copies)`, because `8^(3r+1) ≤ 8^(3c) 8^166 r`
(`8^(6j) ≤ r`), `r ≤ 2c`, and `c² / ρ^c → 0`. -/
theorem base8_windows (ε : ℝ) (hε : 0 < ε) : ∃ j c : ℕ, 1 ≤ j ∧
    n08 ≤ 3 * c ∧ infixOverhead 8 3 j + c = 239 ^ (j * 239) ∧
    (8 : ℝ) ^ (3 * (infixOverhead 8 3 j + c) + 1) * ((3 * (infixOverhead 8 3 j + c) : ℕ) : ℝ) ≤
      ε * (C.highVals 6 (3 * c + 1) 0 (3 * c)).card := by
  obtain ⟨L, hL, hLpos⟩ : ∃ L : ℝ, L = 8 ^ 166 ∧ 0 < L := ⟨_, rfl, pow_pos (by norm_num) _⟩
  obtain ⟨κ, hκ, hκpos⟩ : ∃ κ : ℝ, κ = (c8 : ℝ) ∧ 0 < κ :=
    ⟨_, rfl, by exact_mod_cast c8_pos⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1601 / 1600) ^ 3 := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := by rw [hρ]; norm_num
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Cc, hC⟩ : ∃ Cc : ℝ, Cc = 12 * L := ⟨_, rfl⟩
  have hCpos : 0 < Cc := by rw [hC]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hρ1
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show 0 < ε * κ / Cc by positivity)))
  obtain ⟨j, hj⟩ : ∃ j, j = Q0 + n08 + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 239 ^ (j * 239) := ⟨_, rfl⟩
  have hrj : 239 * j < r := by
    rw [hr, mul_comm j]
    exact Nat.lt_pow_self (by norm_num)
  have hov : infixOverhead 8 3 j = 55 + 2 * j := by unfold infixOverhead; omega
  obtain ⟨c, hc⟩ : ∃ c, c = r - (55 + 2 * j) := ⟨_, rfl⟩
  refine ⟨j, c, by omega, by omega, by rw [hov, ← hr]; omega, ?_⟩
  rw [hov, show 55 + 2 * j + c = r by omega]
  have hcQ : Q0 ≤ c := by omega
  have hr2c : r ≤ 2 * c := by omega
  have h88 : 8 ^ (6 * j) ≤ r := by
    rw [hr]
    calc 8 ^ (6 * j) ≤ 239 ^ (6 * j) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 239 ^ (j * 239) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgrow := growth8_real hM hB hBz hz hbase hw hy (3 * c) (by omega)
  rw [← hκ] at hgrow
  have h132 : (1601 / 200 : ℝ) ^ (3 * c) = (8 : ℝ) ^ (3 * c) * ρ ^ c := by
    rw [hρ, ← pow_mul, ← mul_pow]; norm_num
  have hQ : Cc * (c : ℝ) ^ 2 < ε * κ * ρ ^ c := by
    have := hQ0 c hcQ
    rw [div_lt_div_iff₀ (pow_pos hρ0 _) hCpos] at this
    linarith
  have h88R : (8 : ℝ) ^ (6 * j) ≤ r := by exact_mod_cast h88
  have hsplit : (8 : ℝ) ^ (3 * r + 1) = (8 : ℝ) ^ (3 * c) * (L * 8 ^ (6 * j)) := by
    rw [hL, ← pow_add, ← pow_add]; congr 1; omega
  have hrR : (r : ℝ) ≤ 2 * c := by exact_mod_cast hr2c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h8c : (0 : ℝ) < (8 : ℝ) ^ (3 * c) := by positivity
  calc (8 : ℝ) ^ (3 * r + 1) * ((3 * r : ℕ) : ℝ)
      = (8 : ℝ) ^ (3 * c) * (L * 8 ^ (6 * j) * (3 * r)) := by rw [hsplit]; push_cast; ring
    _ ≤ (8 : ℝ) ^ (3 * c) * (L * r * (3 * r)) := by gcongr
    _ = (8 : ℝ) ^ (3 * c) * (3 * L * (r : ℝ) ^ 2) := by ring
    _ ≤ (8 : ℝ) ^ (3 * c) * (3 * L * (2 * c) ^ 2) := by gcongr
    _ = (8 : ℝ) ^ (3 * c) * (Cc * (c : ℝ) ^ 2) := by rw [hC]; ring
    _ ≤ (8 : ℝ) ^ (3 * c) * (ε * κ * ρ ^ c) := by gcongr
    _ = ε * (κ * (1601 / 200 : ℝ) ^ (3 * c)) := by rw [h132]; ring
    _ ≤ ε * (C.highVals 6 (3 * c + 1) 0 (3 * c)).card := by gcongr

end

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 8**, given
Matveev's theorem (`MatveevRational`) and the base-8 counts (`Base8Counts`), both hypotheses. -/
theorem orderlyFriedman_density_one_base8 (hM : MatveevRational) (hC : Base8Counts) :
    HasDensityOne (OrderlyFriedman 8) := by
  obtain ⟨C, hB, hBz, hz, hbase, hw, hy⟩ := hC
  refine hasDensityOne_of_windows (b := 8) (by norm_num) fun ε hε => ?_
  obtain ⟨j, c, hj, hc, hr, hbig⟩ := base8_windows hM hB hBz hz hbase hw hy ε hε
  have hlen : (rep pat8 (infixOverhead 8 3 j + c)).length = 3 * (infixOverhead 8 3 j + c) := by
    rw [length_rep]; rfl
  refine ⟨rep pat8 (infixOverhead 8 3 j + c), C.highVals 6 (3 * c + 1) 0 (3 * c), ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp [infixOverhead] at this
  · intro d hd
    have := mem_rep hd
    simp only [pat8, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [hlen]; exact hbig
  · intro k hk x t N hx ht hN
    obtain ⟨hkm, hk2⟩ := C.highVals_makes (levelsOk_64 hB hBz hz) hk
    have hkm' : Makes 8 (rep pat8 c) k := by
      rw [← piece_zero_mul]
      exact hkm
    have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk2
    refine orderlyFriedman_infix (S := pat8) (j := j) (c := c) (by norm_num) (by simp [pat8])
      (by simp [pat8]) ?_ hj (by rw [chunkValue_pat8]; exact hr) hk1 hkm' hx ht hN
    intro d hd
    simp only [pat8, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega

end OrderlyFriedman
