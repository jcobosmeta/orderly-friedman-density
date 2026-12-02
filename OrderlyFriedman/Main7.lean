/-
# Orderly Friedman numbers have density 1 in base 7 (given Matveev's theorem)

The same three steps as base 6 (`Main6.lean`):

* `Cert7`: runs of `3456…` have at least `c₇ (351/50)^n` distinct values (`growth7`), each made by
  the run's digits; the decoding behind it needs Matveev's theorem, so it is a hypothesis;
* `Infix`: a window of copies of `3456` (value `σ = 1266`), followed by `k` digits, makes a term
  whenever the last copies of the window make `k`;
* `Positions`: enough such positions `k` give density 1.

`base7_windows` is the asymptotic step: `351/50 > 7`, so with `ρ = (351/350)^4 > 1` the values
of `c` copies beat `7^(4c)` by `ρ^c`, which outgrows the window's polynomial overhead.
-/
import OrderlyFriedman.Cert7
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrderlyFriedman
open SlotCert

theorem chunkValue_pat7 : Expr.chunkValue 7 pat7 = 1266 := by decide

/-- The growth bound in `ℝ`. -/
theorem growth7_real (hM : MatveevRational) (n : ℕ) (hn : 4 ≤ n) :
    (c7 : ℝ) * (351 / 50 : ℝ) ^ n ≤ (cert7.toNest.highVals 0 (n + 1) 0 n).card := by
  have := growth7 hM n hn 0 (by norm_num)
  have h' : ((c7 * (351 / 50 : ℚ) ^ n : ℚ) : ℝ) ≤ (((cert7.toNest.highVals 0 (n + 1) 0 n).card : ℚ) : ℝ) :=
    Rat.cast_le.mpr this
  push_cast at h'
  exact h'

/-- The asymptotic step for base 7. With `r = 1266^(1266 j)` copies in the window, of which the
last `c` make `k`: `7^(4r+1) · 4r ≤ ε · #values(c copies)`, because `7^(4r+1) ≤ 7^(4c) 7^217 r`
(`7^(8j) ≤ r`), `r ≤ 2c`, and `c² / ρ^c → 0`. -/
theorem base7_windows (hM : MatveevRational) (ε : ℝ) (hε : 0 < ε) : ∃ j c : ℕ, 1 ≤ j ∧
    4 ≤ 4 * c ∧ infixOverhead 7 4 j + c = 1266 ^ (j * 1266) ∧
    (7 : ℝ) ^ (4 * (infixOverhead 7 4 j + c) + 1) * ((4 * (infixOverhead 7 4 j + c) : ℕ) : ℝ) ≤
      ε * (cert7.toNest.highVals 0 (4 * c + 1) 0 (4 * c)).card := by
  -- the large constants stay symbols
  obtain ⟨L, hL, hLpos⟩ : ∃ L : ℝ, L = 7 ^ 217 ∧ 0 < L := ⟨_, rfl, pow_pos (by norm_num) _⟩
  obtain ⟨κ, hκ, hκpos⟩ : ∃ κ : ℝ, κ = (c7 : ℝ) ∧ 0 < κ :=
    ⟨_, rfl, by exact_mod_cast c7_pos⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (351 / 350) ^ 4 := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := by rw [hρ]; norm_num
  have hρ0 : 0 < ρ := by linarith
  -- c² / ρ^c → 0: from some Q0 on, C c² < ε κ ρ^c
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 16 * L := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hρ1
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show 0 < ε * κ / C by positivity)))
  -- the window
  obtain ⟨j, hj⟩ : ∃ j, j = Q0 + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1266 ^ (j * 1266) := ⟨_, rfl⟩
  have hrj : 1266 * j < r := by
    rw [hr, mul_comm j]
    exact Nat.lt_pow_self (by norm_num)
  have hov : infixOverhead 7 4 j = 54 + 2 * j := by unfold infixOverhead; omega
  obtain ⟨c, hc⟩ : ∃ c, c = r - (54 + 2 * j) := ⟨_, rfl⟩
  refine ⟨j, c, by omega, by omega, by rw [hov, ← hr]; omega, ?_⟩
  rw [hov, show 54 + 2 * j + c = r by omega]
  have hcQ : Q0 ≤ c := by omega
  have hr2c : r ≤ 2 * c := by omega
  have h66 : 7 ^ (8 * j) ≤ r := by
    rw [hr]
    calc 7 ^ (8 * j) ≤ 1266 ^ (8 * j) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 1266 ^ (j * 1266) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- in ℝ
  have hgrow := growth7_real hM (4 * c) (by omega)
  rw [← hκ] at hgrow
  have h132 : (351 / 50 : ℝ) ^ (4 * c) = (7 : ℝ) ^ (4 * c) * ρ ^ c := by
    rw [hρ, ← pow_mul, ← mul_pow]; norm_num
  have hQ : C * (c : ℝ) ^ 2 < ε * κ * ρ ^ c := by
    have := hQ0 c hcQ
    rw [div_lt_div_iff₀ (pow_pos hρ0 _) hCpos] at this
    linarith
  have h66R : (7 : ℝ) ^ (8 * j) ≤ r := by exact_mod_cast h66
  have hsplit : (7 : ℝ) ^ (4 * r + 1) = (7 : ℝ) ^ (4 * c) * (L * 7 ^ (8 * j)) := by
    rw [hL, ← pow_add, ← pow_add]; congr 1; omega
  have hrR : (r : ℝ) ≤ 2 * c := by exact_mod_cast hr2c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h6c : (0 : ℝ) < (7 : ℝ) ^ (4 * c) := by positivity
  calc (7 : ℝ) ^ (4 * r + 1) * ((4 * r : ℕ) : ℝ)
      = (7 : ℝ) ^ (4 * c) * (L * 7 ^ (8 * j) * (4 * r)) := by rw [hsplit]; push_cast; ring
    _ ≤ (7 : ℝ) ^ (4 * c) * (L * r * (4 * r)) := by gcongr
    _ = (7 : ℝ) ^ (4 * c) * (4 * L * (r : ℝ) ^ 2) := by ring
    _ ≤ (7 : ℝ) ^ (4 * c) * (4 * L * (2 * c) ^ 2) := by gcongr
    _ = (7 : ℝ) ^ (4 * c) * (C * (c : ℝ) ^ 2) := by rw [hC]; ring
    _ ≤ (7 : ℝ) ^ (4 * c) * (ε * κ * ρ ^ c) := by gcongr
    _ = ε * (κ * (351 / 50 : ℝ) ^ (4 * c)) := by rw [h132]; ring
    _ ≤ ε * (cert7.toNest.highVals 0 (4 * c + 1) 0 (4 * c)).card := by gcongr

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 7**, given
Matveev's theorem (`MatveevRational`, a hypothesis: stated, not proved). -/
theorem orderlyFriedman_density_one_base7 (hM : MatveevRational) :
    HasDensityOne (OrderlyFriedman 7) := by
  refine hasDensityOne_of_windows (b := 7) (by norm_num) fun ε hε => ?_
  obtain ⟨j, c, hj, hc, hr, hbig⟩ := base7_windows hM ε hε
  have hlen : (rep pat7 (infixOverhead 7 4 j + c)).length = 4 * (infixOverhead 7 4 j + c) := by
    rw [length_rep]; rfl
  refine ⟨rep pat7 (infixOverhead 7 4 j + c), cert7.toNest.highVals 0 (4 * c + 1) 0 (4 * c), ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  · intro d hd
    have := mem_rep hd
    simp only [pat7, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [hlen]; exact hbig
  · intro k hk x t N hx ht hN
    obtain ⟨hkm, hk2⟩ := cert7.toNest.highVals_makes (NestCert.levelsOk_64 rfl rfl rfl) hk
    have hkm' : Makes 7 (rep pat7 c) k := by
      rw [← piece_zero_mul]
      exact hkm
    have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk2
    refine orderlyFriedman_infix (S := pat7) (j := j) (c := c) (by norm_num) (by simp [pat7])
      (by simp [pat7]) ?_ hj (by rw [chunkValue_pat7]; exact hr) hk1 hkm' hx ht hN
    intro d hd
    simp only [pat7, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega

end OrderlyFriedman
