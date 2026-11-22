/-
# Orderly Friedman numbers have density 1 in base 5

The pieces fit together like this (paper, Proposition 3.3 and Section 5):

* `Base5`: runs of `234…` make many distinct integers (Brand's towers, `count5_900`);
* `Infix`: a window of copies of `234`, followed by `k` digits, makes a term whenever the last
  copies of the window make `k`;
* `Positions`: enough such positions `k` give density 1.

`base5_windows` is the asymptotic step in between: the window can be chosen so that the number
of positions beats `m · 5^(m+1)` by any factor.
-/
import PtpLean.Base5
import PtpLean.Infix
import PtpLean.Positions

namespace PtpLean

theorem length_rep (S : List ℕ) (c : ℕ) : (rep S c).length = S.length * c := by
  simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate, mul_comm]

theorem mem_rep {S : List ℕ} {c d : ℕ} (h : d ∈ rep S c) : d ∈ S := by
  simp only [rep, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨_, rfl⟩, hl⟩ := h
  exact hl

/-- The growth step: `count5_900` and `count_mul_le` give at least `(1.8 · 5^900)^⌊c/300⌋`
layouts for `3c` digits, and with `r = 69^(69 j)` copies in the window this beats
`m · 5^(m+1) / ε` for `j` large enough. -/
theorem base5_windows (ε : ℝ) (hε : 0 < ε) : ∃ j c : ℕ, 1 ≤ j ∧ 1 ≤ c ∧
    infixOverhead 5 3 j + c = 69 ^ (j * 69) ∧
    (5 : ℝ) ^ (3 * (infixOverhead 5 3 j + c) + 1) * ((3 * (infixOverhead 5 3 j + c) : ℕ) : ℝ) ≤
      ε * count Q5 3 6 0 (3 * c) := by
  sorry

/-- **Orderly Friedman numbers (A080035's rules) have natural density 1 in base 5.** -/
theorem orderlyFriedman_density_one_base5 : HasDensityOne (OrderlyFriedman 5) := by
  refine hasDensityOne_of_windows (b := 5) (by norm_num) fun ε hε => ?_
  obtain ⟨j, c, hj, hc, hr, hbig⟩ := base5_windows ε hε
  have hσ : Expr.chunkValue 5 pat5 = 69 := by decide
  obtain ⟨T, hT, hTm⟩ := cert5.exists_values (h := 0) (n := 3 * c) (by decide) (by decide)
    (by omega)
  have hT' : count Q5 3 6 0 (3 * c) ≤ T.card := hT
  have hlen : (rep pat5 (infixOverhead 5 3 j + c)).length = 3 * (infixOverhead 5 3 j + c) := by
    rw [length_rep]; rfl
  refine ⟨rep pat5 (infixOverhead 5 3 j + c), T, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  · intro d hd
    have := mem_rep hd
    simp only [pat5, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [hlen]
    refine hbig.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    exact_mod_cast hT'
  · intro k hk x t N hx ht hN
    obtain ⟨hk2, hkm⟩ := hTm k hk
    have hkm' : Makes 5 (rep pat5 c) k := by
      rw [← piece_zero_mul]
      exact hkm
    refine orderlyFriedman_infix (S := pat5) (j := j) (c := c) (by norm_num) (by simp [pat5])
      (by simp [pat5]) ?_ hj (by rw [hσ]; exact hr) (by omega) hkm' hx ht hN
    intro d hd
    simp only [pat5, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega

end PtpLean
