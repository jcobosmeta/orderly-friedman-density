/-
# Orderly Friedman numbers have density 1 in base 6 (given Matveev's theorem)

The same three steps as base 5 (`Main.lean`), with the slot encoding in place of Brand's towers:

* `Cert6`: runs of `345…` have at least `c₆ (13/2)^n` distinct values (`growth6`), each made by
  the run's digits; the decoding behind it needs Matveev's theorem, so it is a hypothesis;
* `Infix`: a window of copies of `345` (value `σ = 137`), followed by `k` digits, makes a term
  whenever the last copies of the window make `k`;
* `Positions`: enough such positions `k` give density 1.

`base6_windows` is the asymptotic step: `13/2 > 6`, so with `ρ = (13/12)^3 > 1` the values
of `c` copies beat `6^(3c)` by `ρ^c`, which outgrows the window's polynomial overhead.
-/
import OrderlyFriedman.Cert6
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrderlyFriedman
open SlotCert

theorem chunkValue_pat6 : Expr.chunkValue 6 pat6 = 137 := by decide

/-- The growth bound in `ℝ`. -/
theorem growth6_real (hM : MatveevRational) (n : ℕ) (hn : 4 ≤ n) :
    (c6 : ℝ) * (13 / 2 : ℝ) ^ n ≤ (cert6.toNest.highVals 0 (n + 1) 0 n).card := by
  have := growth6 hM n hn 0 (by norm_num)
  have h' : ((c6 * (13 / 2 : ℚ) ^ n : ℚ) : ℝ) ≤ (((cert6.toNest.highVals 0 (n + 1) 0 n).card : ℚ) : ℝ) :=
    Rat.cast_le.mpr this
  push_cast at h'
  exact h'

/-- The asymptotic step for base 6. With `r = 137^(137 j)` copies in the window, of which the
last `c` make `k`: `6^(3r+1) · 3r ≤ ε · #values(c copies)`, because `6^(3r+1) ≤ 6^(3c) 6^142 r`
(`6^(6j) ≤ r`), `r ≤ 2c`, and `c² / ρ^c → 0`. -/
theorem base6_windows (hM : MatveevRational) (ε : ℝ) (hε : 0 < ε) : ∃ j c : ℕ, 1 ≤ j ∧
    4 ≤ 3 * c ∧ infixOverhead 6 3 j + c = 137 ^ (j * 137) ∧
    (6 : ℝ) ^ (3 * (infixOverhead 6 3 j + c) + 1) * ((3 * (infixOverhead 6 3 j + c) : ℕ) : ℝ) ≤
      ε * (cert6.toNest.highVals 0 (3 * c + 1) 0 (3 * c)).card := by
  -- the large constants stay symbols
  obtain ⟨L, hL, hLpos⟩ : ∃ L : ℝ, L = 6 ^ 142 ∧ 0 < L := ⟨_, rfl, pow_pos (by norm_num) _⟩
  obtain ⟨κ, hκ, hκpos⟩ : ∃ κ : ℝ, κ = (c6 : ℝ) ∧ 0 < κ :=
    ⟨_, rfl, by exact_mod_cast c6_pos⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (13 / 12) ^ 3 := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := by rw [hρ]; norm_num
  have hρ0 : 0 < ρ := by linarith
  -- c² / ρ^c → 0: from some Q0 on, C c² < ε κ ρ^c
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 * L := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hρ1
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show 0 < ε * κ / C by positivity)))
  -- the window
  obtain ⟨j, hj⟩ : ∃ j, j = Q0 + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 137 ^ (j * 137) := ⟨_, rfl⟩
  have hrj : 137 * j < r := by
    rw [hr, mul_comm j]
    exact Nat.lt_pow_self (by norm_num)
  have hov : infixOverhead 6 3 j = 47 + 2 * j := by unfold infixOverhead; omega
  obtain ⟨c, hc⟩ : ∃ c, c = r - (47 + 2 * j) := ⟨_, rfl⟩
  refine ⟨j, c, by omega, by omega, by rw [hov, ← hr]; omega, ?_⟩
  rw [hov, show 47 + 2 * j + c = r by omega]
  have hcQ : Q0 ≤ c := by omega
  have hr2c : r ≤ 2 * c := by omega
  have h66 : 6 ^ (6 * j) ≤ r := by
    rw [hr]
    calc 6 ^ (6 * j) ≤ 137 ^ (6 * j) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 137 ^ (j * 137) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- in ℝ
  have hgrow := growth6_real hM (3 * c) (by omega)
  rw [← hκ] at hgrow
  have h132 : (13 / 2 : ℝ) ^ (3 * c) = (6 : ℝ) ^ (3 * c) * ρ ^ c := by
    rw [hρ, ← pow_mul, ← mul_pow]; norm_num
  have hQ : C * (c : ℝ) ^ 2 < ε * κ * ρ ^ c := by
    have := hQ0 c hcQ
    rw [div_lt_div_iff₀ (pow_pos hρ0 _) hCpos] at this
    linarith
  have h66R : (6 : ℝ) ^ (6 * j) ≤ r := by exact_mod_cast h66
  have hsplit : (6 : ℝ) ^ (3 * r + 1) = (6 : ℝ) ^ (3 * c) * (L * 6 ^ (6 * j)) := by
    rw [hL, ← pow_add, ← pow_add]; congr 1; omega
  have hrR : (r : ℝ) ≤ 2 * c := by exact_mod_cast hr2c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h6c : (0 : ℝ) < (6 : ℝ) ^ (3 * c) := by positivity
  calc (6 : ℝ) ^ (3 * r + 1) * ((3 * r : ℕ) : ℝ)
      = (6 : ℝ) ^ (3 * c) * (L * 6 ^ (6 * j) * (3 * r)) := by rw [hsplit]; push_cast; ring
    _ ≤ (6 : ℝ) ^ (3 * c) * (L * r * (3 * r)) := by gcongr
    _ = (6 : ℝ) ^ (3 * c) * (3 * L * (r : ℝ) ^ 2) := by ring
    _ ≤ (6 : ℝ) ^ (3 * c) * (3 * L * (2 * c) ^ 2) := by gcongr
    _ = (6 : ℝ) ^ (3 * c) * (C * (c : ℝ) ^ 2) := by rw [hC]; ring
    _ ≤ (6 : ℝ) ^ (3 * c) * (ε * κ * ρ ^ c) := by gcongr
    _ = ε * (κ * (13 / 2 : ℝ) ^ (3 * c)) := by rw [h132]; ring
    _ ≤ ε * (cert6.toNest.highVals 0 (3 * c + 1) 0 (3 * c)).card := by gcongr

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 6**, given
Matveev's theorem (`MatveevRational`, a hypothesis: stated, not proved). -/
theorem orderlyFriedman_density_one_base6 (hM : MatveevRational) :
    HasDensityOne (OrderlyFriedman 6) := by
  refine hasDensityOne_of_windows (b := 6) (by norm_num) fun ε hε => ?_
  obtain ⟨j, c, hj, hc, hr, hbig⟩ := base6_windows hM ε hε
  have hlen : (rep pat6 (infixOverhead 6 3 j + c)).length = 3 * (infixOverhead 6 3 j + c) := by
    rw [length_rep]; rfl
  refine ⟨rep pat6 (infixOverhead 6 3 j + c), cert6.toNest.highVals 0 (3 * c + 1) 0 (3 * c), ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  · intro d hd
    have := mem_rep hd
    simp only [pat6, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [hlen]; exact hbig
  · intro k hk x t N hx ht hN
    obtain ⟨hkm, hk2⟩ := cert6.toNest.highVals_makes (NestCert.levelsOk_64 rfl rfl rfl) hk
    have hkm' : Makes 6 (rep pat6 c) k := by
      rw [← piece_zero_mul]
      exact hkm
    have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk2
    refine orderlyFriedman_infix (S := pat6) (j := j) (c := c) (by norm_num) (by simp [pat6])
      (by simp [pat6]) ?_ hj (by rw [chunkValue_pat6]; exact hr) hk1 hkm' hx ht hN
    intro d hd
    simp only [pat6, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega

end OrderlyFriedman
