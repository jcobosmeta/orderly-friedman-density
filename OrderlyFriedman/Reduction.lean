/-
# Density 1 from counts along a subsequence of lengths

`Main6` to `Main9` need the count at every length: their infix uses `r = σ ^ (j σ)` copies, a
sparse set of block lengths. A count that holds only for infinitely many lengths (what a
generating function that diverges at `1/λ` gives, as in the paper's base-10 proof) needs blocks of
any length. Here `R` is written in base `b` by Horner's rule, which costs `O(b log R)` copies
(`makes_horner`), padded to an exact number of copies by `S/S` and `S^(S−S)` (`makes_pad`), and
`orderlyFriedman_infix_q` does the rest. The overhead stays logarithmic, so there is still no digit
budget: any growth rate above `b` is enough (`hasDensityOne_of_copies`).
-/
import OrderlyFriedman.Infix
import OrderlyFriedman.Positions
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrderlyFriedman
open Expr

section Copies

variable {b : ℕ} {S : List ℕ} (hS : S ≠ []) (hS0 : S.head? ≠ some 0) (hSb : ∀ d ∈ S, d < b)
  (hb : 2 ≤ b)
include hS hS0 hSb hb

/-- **Any `R ≥ 1` from few copies.** `R` in base `b` by Horner's rule,
`(…(a_k × b + a_{k−1}) × b + …) + a_0`, with `b` and each nonzero digit `a` made by
`(S + … + S) / S`: at most `(2b + 3)(log_b R + 1)` copies. -/
theorem makes_horner : ∀ R : ℕ, 1 ≤ R →
    ∃ q, q ≤ (2 * b + 3) * (Nat.log b R + 1) ∧ Makes b (rep S q) (R : ℚ) := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro hR
  by_cases hRb : R < b
  · refine ⟨R + 1, ?_, makes_nat hS hS0 hSb hb hR⟩
    rw [Nat.log_of_lt hRb]
    omega
  · push_neg at hRb
    have hb1 : 1 < b := by omega
    set R' := R / b with hR'
    have hR'1 : 1 ≤ R' := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hR'lt : R' < R := Nat.div_lt_self (by omega) hb1
    obtain ⟨q', hq', hm'⟩ := ih R' hR'lt hR'1
    have hlog : Nat.log b R = Nat.log b R' + 1 := by
      have h1 : 0 < Nat.log b R := Nat.log_pos hb1 hRb
      rw [hR', Nat.log_div_base]
      omega
    have h2 : R = R' * b + R % b := by
      rw [hR', mul_comm]; exact (Nat.div_add_mod R b).symm
    have hRq : (R : ℚ) = (R' : ℚ) * b + ((R % b : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← h2]
    have hB := makes_nat hS hS0 hSb hb (m := b) (by omega)
    have hbound : (2 * b + 3) * (Nat.log b R + 1) =
        (2 * b + 3) * (Nat.log b R' + 1) + (2 * b + 3) := by
      rw [hlog]; ring
    by_cases ha : R % b = 0
    · refine ⟨q' + (b + 1), by rw [hbound]; omega, ?_⟩
      have := hm'.mul hB
      rw [← rep_add] at this
      rw [hRq, ha, Nat.cast_zero, add_zero]
      exact this
    · have ha1 : 1 ≤ R % b := Nat.pos_of_ne_zero ha
      have hab : R % b < b := Nat.mod_lt _ (by omega)
      refine ⟨q' + (b + 1) + (R % b + 1), by rw [hbound]; omega, ?_⟩
      have := (hm'.mul hB).add (makes_nat hS hS0 hSb hb ha1)
      rw [← rep_add, ← rep_add] at this
      rw [hRq]
      exact this

/-- **Padding.** Two or more extra copies change nothing: `× S/S` (2 copies), `× S^(S−S)`
(3 copies). -/
theorem makes_pad {q : ℕ} {x : ℚ} (h : Makes b (rep S q) x) (d : ℕ) (hd : 2 ≤ d) :
    Makes b (rep S (q + d)) x := by
  have h2 : ∀ {q' : ℕ}, Makes b (rep S q') x → Makes b (rep S (q' + 2)) x := fun h' => by
    have := h'.mul (makes_one hS hS0 hSb hb)
    rwa [← rep_add, mul_one] at this
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | h4
  · exact h2 h
  · have hz : Makes b (rep S 2) ((0 : ℕ) : ℚ) := by
      have := (makes_copy hS hS0 hSb).sub (makes_copy hS hS0 hSb)
      rw [← rep_add, sub_self] at this
      simpa using this
    have h1 := (makes_copy hS hS0 hSb).pow hz (Or.inl (chunkValue_ne_zero hS hS0 hb))
    rw [← rep_add, pow_zero] at h1
    have := h.mul h1
    rw [← rep_add, mul_one] at this
    simpa using this
  · have := h2 (ih (d - 2) (by omega) (by omega))
    rwa [show q + (d - 2) + 2 = q + d by omega] at this

end Copies

/-- **Density 1 from counts along a subsequence.** If, for arbitrarily large `c`, the `c` copies
of a block `S` (`ℓ` digits) make at least `c₀ λ^(ℓ c)` distinct positive integers, with `λ > b`,
then the orderly Friedman numbers have density 1 in base `b`. -/
theorem hasDensityOne_of_copies {b : ℕ} (hb : 2 ≤ b) {S : List ℕ} (hS : S ≠ [])
    (hS0 : S.head? ≠ some 0) (hSb : ∀ d ∈ S, d < b) {lam c0 : ℝ} (hlam : (b : ℝ) < lam)
    (hc0 : 0 < c0)
    (hinf : ∀ N : ℕ, ∃ c, N ≤ c ∧ ∃ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k ∧ Makes b (rep S c) k) ∧
      c0 * lam ^ (S.length * c) ≤ K.card) :
    HasDensityOne (OrderlyFriedman b) := by
  set ℓ := S.length with hℓ
  have hℓ1 : 1 ≤ ℓ := List.length_pos_iff.mpr hS
  have hℓ0 : 0 < ℓ := hℓ1
  have hbpos : 0 < b := by omega
  refine hasDensityOne_of_windows hb fun ε hε => ?_
  -- the constants: `a` copies per base-`b` digit of `R`, `κ` bounds `b^O / c^(2a)`
  set a := 2 * b + 3 with ha
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  set κ : ℝ := (b : ℝ) ^ (4 * b + 3 * ℓ + 16) * (2 * b) ^ (2 * a) with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ : ℝ := (lam / b) ^ ℓ with hρ
  have hρ1 : 1 < ρ := one_lt_pow₀ ((one_lt_div hb0).mpr hlam) (by omega)
  set δ : ℝ := ε * c0 / (2 * ℓ * b * κ ^ ℓ) with hδ
  have hδ0 : 0 < δ := by positivity
  -- for large `c`: `κ c^(2a) < b^c` and `c^(2aℓ+1) < δ ρ^c`
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) hbR).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / κ by positivity)))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a * ℓ + 1) hρ1).eventually
      (gt_mem_nhds hδ0))
  obtain ⟨c, hc, K, hK, hKc⟩ := hinf (N1 + N2 + 1)
  have hc1 : 1 ≤ c := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
  -- the block: `R = O + c` copies, `R` made by exactly `q0` copies
  set L := Nat.log b (2 * c) with hL
  set q0 := a * (L + 1) + 2 with hq0
  set O := infixOverheadQ b ℓ q0 with hO
  set R := O + c with hR
  have hbL : b ^ L ≤ 2 * c := Nat.pow_log_le_self b (by omega)
  -- `b^O ≤ κ c^(2a)`
  have hbO : (b : ℝ) ^ O ≤ κ * (c : ℝ) ^ (2 * a) := by
    have hsplit : O = (4 * b + 3 * ℓ + 16) + (L + 1) * (2 * a) := by
      rw [hO, infixOverheadQ, hq0]; ring
    have hbL' : (b : ℝ) ^ (L + 1) ≤ 2 * b * c := by
      have : ((b ^ L : ℕ) : ℝ) ≤ ((2 * c : ℕ) : ℝ) := by exact_mod_cast hbL
      push_cast at this
      rw [pow_succ]; nlinarith
    rw [hsplit, pow_add, pow_mul (b : ℝ) (L + 1) (2 * a), hκ, mul_assoc, ← mul_pow]
    gcongr
  -- `O < c`, so `R ≤ 2 c`
  have hOc : O < c := by
    have h1 := hN1 c (by omega)
    rw [div_lt_div_iff₀ (pow_pos hb0 _) hκ0] at h1
    have h2 : (b : ℝ) ^ O < (b : ℝ) ^ c := by linarith
    exact (pow_lt_pow_iff_right₀ hbR).mp h2
  have hR2 : R ≤ 2 * c := by omega
  -- `q0` copies make `R`
  obtain ⟨q, hq, hRm⟩ := makes_horner hS hS0 hSb hb R (by omega)
  have hlogR : Nat.log b R ≤ L := Nat.log_mono_right hR2
  have hqq : q + 2 ≤ q0 := by
    have : (2 * b + 3) * (Nat.log b R + 1) ≤ a * (L + 1) := by
      rw [ha]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hRq0 : Makes b (rep S q0) (R : ℚ) := by
    have := makes_pad hS hS0 hSb hb hRm (q0 - q) (by omega)
    rwa [show q + (q0 - q) = q0 by omega] at this
  refine ⟨rep S R, K, ?_, fun d hd => hSb d (mem_rep hd), ?_, ?_⟩
  · intro h
    have h1 := congrArg List.length h
    rw [length_rep, List.length_nil] at h1
    exact absurd h1 (Nat.mul_pos hℓ0 (by omega)).ne'
  · -- `b^(ℓR+1) ℓR ≤ ε |K|`
    rw [length_rep]
    have hlen : ((ℓ * R : ℕ) : ℝ) ≤ 2 * ℓ * c := by
      have : ℓ * R ≤ 2 * ℓ * c := by
        calc ℓ * R ≤ ℓ * (2 * c) := Nat.mul_le_mul_left _ hR2
          _ = 2 * ℓ * c := by ring
      exact_mod_cast this
    have hpow : (b : ℝ) ^ (ℓ * R + 1) ≤ (b : ℝ) ^ (ℓ * c) * ((κ * (c : ℝ) ^ (2 * a)) ^ ℓ * b) := by
      rw [show ℓ * R + 1 = ℓ * c + (O * ℓ + 1) by rw [hR]; ring, pow_add, pow_succ,
        pow_mul (b : ℝ) O ℓ]
      gcongr
    have h2 := hN2 c (by omega)
    rw [div_lt_iff₀ (pow_pos (by linarith) _)] at h2
    have h2' := h2.le
    have hbne : (b : ℝ) ≠ 0 := hb0.ne'
    have hbl : (b : ℝ) * (lam / b) = lam := by field_simp
    have hlamc : (b : ℝ) ^ (ℓ * c) * ρ ^ c = lam ^ (ℓ * c) := by
      rw [hρ, ← pow_mul, mul_comm ℓ c, ← mul_pow, hbl]
    have hne : (2 * ℓ * b * κ ^ ℓ : ℝ) ≠ 0 := by positivity
    have hd : (2 * ℓ * b * κ ^ ℓ : ℝ) * δ = ε * c0 := by rw [hδ]; field_simp
    have hKR : ε * (c0 * lam ^ (ℓ * c)) ≤ ε * K.card := by gcongr
    have hX : 0 ≤ (b : ℝ) ^ (ℓ * c) := by positivity
    calc (b : ℝ) ^ (ℓ * R + 1) * ((ℓ * R : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (ℓ * c) * ((κ * (c : ℝ) ^ (2 * a)) ^ ℓ * b) * (2 * ℓ * c) := by gcongr
      _ = (b : ℝ) ^ (ℓ * c) * ((2 * ℓ * b * κ ^ ℓ) * (c : ℝ) ^ (2 * a * ℓ + 1)) := by ring
      _ ≤ (b : ℝ) ^ (ℓ * c) * ((2 * ℓ * b * κ ^ ℓ) * (δ * ρ ^ c)) := by gcongr
      _ = ε * (c0 * ((b : ℝ) ^ (ℓ * c) * ρ ^ c)) := by
          linear_combination ((b : ℝ) ^ (ℓ * c) * ρ ^ c) * hd
      _ = ε * (c0 * lam ^ (ℓ * c)) := by rw [hlamc]
      _ ≤ ε * K.card := hKR
  · intro k hk x t N hx ht hN
    obtain ⟨hk1, hkm⟩ := hK k hk
    exact orderlyFriedman_infix_q hb hS hS0 hSb hRq0 rfl hk1 hkm hx ht hN

/-! ### Runs from any phase -/

section Runs

variable {b : ℕ} {S : List ℕ} (hS : S ≠ []) (hSb : ∀ d ∈ S, d < b) (hnz : ∀ d ∈ S, d ≠ 0)
  (hb : 2 ≤ b)

include hS in
theorem mem_piece {g s d : ℕ} (hd : d ∈ piece S g s) : d ∈ S := by
  simp only [piece, List.mem_map, List.mem_range] at hd
  obtain ⟨i, _, rfl⟩ := hd
  have hi : (g + i) % S.length < S.length := Nat.mod_lt _ (List.length_pos_iff.mpr hS)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

include hS hSb hnz hb in
/-- A nonempty piece of a pattern with no zero digit is a chunk, with a positive value. -/
theorem makes_piece_chunk {g s : ℕ} (hs : 1 ≤ s) :
    Makes b (piece S g s) (chunkValue b (piece S g s)) ∧ 1 ≤ chunkValue b (piece S g s) := by
  have hne : piece S g s ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [piece] at this
    omega
  have hhead : (piece S g s).head? ≠ some 0 := fun h0 =>
    hnz 0 (mem_piece hS (List.mem_of_mem_head? h0)) rfl
  exact ⟨Makes.chunk ⟨hne, fun d hd => hSb d (mem_piece hS hd), fun h0 => absurd h0 hhead⟩,
    chunkValue_pos hb hne hhead⟩

include hS hSb hnz hb in
/-- The digits of the copy before a run starting at phase `h` multiply its values by a fixed
`p ≥ 1`. -/
theorem pad_left (h : ℕ) : ∃ p : ℕ, 1 ≤ p ∧ ∀ (t : List ℕ) (k : ℕ), Makes b t k →
    Makes b (piece S 0 h ++ t) ((p * k : ℕ) : ℚ) := by
  by_cases h0 : h = 0
  · refine ⟨1, le_rfl, fun t k hk => ?_⟩
    subst h0
    simpa [piece] using hk
  · obtain ⟨hm, hp⟩ := makes_piece_chunk hS hSb hnz hb (g := 0) (s := h) (by omega)
    refine ⟨_, hp, fun t k hk => ?_⟩
    have := hm.mul hk
    push_cast
    exact this

include hS hSb hnz hb in
/-- The rest of the last copy, after a run, multiplies its values by a fixed `q ≥ 1`. -/
theorem pad_right (e s : ℕ) : ∃ q : ℕ, 1 ≤ q ∧ ∀ (t : List ℕ) (k : ℕ), Makes b t k →
    Makes b (t ++ piece S e s) ((k * q : ℕ) : ℚ) := by
  by_cases h0 : s = 0
  · refine ⟨1, le_rfl, fun t k hk => ?_⟩
    subst h0
    simpa [piece] using hk
  · obtain ⟨hm, hq⟩ := makes_piece_chunk hS hSb hnz hb (g := e) (s := s) (by omega)
    refine ⟨_, hq, fun t k hk => ?_⟩
    have := hk.mul hm
    push_cast
    exact this

end Runs

/-- **Density 1 from runs along a subsequence.** If, for arbitrarily large `n`, the `n` digits of
the pattern `S` (no zero digit) from some phase make at least `c₀ λ^n` distinct positive integers,
with `λ > b`, then the orderly Friedman numbers have density 1 in base `b`. The run is padded to
whole copies by the digits around it (`pad_left`, `pad_right`), which multiply every value by
the same constants. -/
theorem hasDensityOne_of_runs {b : ℕ} (hb : 2 ≤ b) {S : List ℕ} (hS : S ≠ [])
    (hSb : ∀ d ∈ S, d < b) (hnz : ∀ d ∈ S, d ≠ 0) {lam c0 : ℝ} (hlam : (b : ℝ) < lam)
    (hc0 : 0 < c0)
    (hinf : ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ h < S.length, ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ Makes b (piece S h n) k) ∧ c0 * lam ^ n ≤ K.card) :
    HasDensityOne (OrderlyFriedman b) := by
  set ℓ := S.length with hℓ
  have hℓ1 : 1 ≤ ℓ := List.length_pos_iff.mpr hS
  have hS0 : S.head? ≠ some 0 := fun h0 => hnz 0 (List.mem_of_mem_head? h0) rfl
  have hlam1 : 1 < lam := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ b by omega)) hlam
  have hlam0 : 0 < lam := by linarith
  have hlne : lam ≠ 0 := hlam0.ne'
  refine hasDensityOne_of_copies hb hS hS0 hSb hlam (c0 := c0 / lam ^ (2 * ℓ))
    (div_pos hc0 (pow_pos hlam0 _)) fun N => ?_
  obtain ⟨n, hn, h, hh, K, hK, hKc⟩ := hinf (ℓ * N)
  set e := (h + n) % ℓ with he
  set s := (ℓ - e) % ℓ with hs
  have hel : e < ℓ := Nat.mod_lt _ (by omega)
  have hdvd : ℓ ∣ h + n + s := by
    rw [hs]
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
      exact Nat.dvd_of_mod_eq_zero (by rw [← he, h0])
    · rw [Nat.mod_eq_of_lt (by omega)]
      have := Nat.div_add_mod (h + n) ℓ
      rw [← he] at this
      exact ⟨(h + n) / ℓ + 1, by rw [mul_add, mul_one]; omega⟩
  obtain ⟨c, hc⟩ := hdvd
  have hsl : s < ℓ := Nat.mod_lt _ (by omega)
  obtain ⟨p, hp, hpm⟩ := pad_left hS hSb hnz hb (S := S) h
  obtain ⟨q, hq, hqm⟩ := pad_right hS hSb hnz hb (S := S) e s
  refine ⟨c, ?_, K.image fun k => p * k * q, ?_, ?_⟩
  · -- `ℓ c ≥ n ≥ ℓ N`
    by_contra hlt
    push_neg at hlt
    have : ℓ * c < ℓ * N := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  · intro k' hk'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨hk1, hkm⟩ := hK k hk
    refine ⟨Nat.mul_le_mul (Nat.mul_le_mul hp hk1) hq, ?_⟩
    have hrep : rep S c = piece S 0 h ++ piece S h n ++ piece S e s := by
      rw [← piece_zero_mul, ← hc, piece_add, piece_add, he]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show h < S.length from hh), hℓ]
    rw [hrep]
    have := hqm _ _ (hpm _ _ hkm)
    exact_mod_cast this
  · -- the count: `ℓ c ≤ n + 2ℓ`, and the padding is injective
    have hinj : Set.InjOn (fun k => p * k * q) K := by
      intro x _ y _ hxy
      have h1 : p * x * q = p * y * q := hxy
      have hp0 : 0 < p * q := Nat.mul_pos (by omega) (by omega)
      have : (p * q) * x = (p * q) * y := by
        calc (p * q) * x = p * x * q := by ring
          _ = p * y * q := h1
          _ = (p * q) * y := by ring
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    rw [Finset.card_image_of_injOn hinj]
    have hlc : ℓ * c ≤ n + 2 * ℓ := by omega
    have hpow : lam ^ (ℓ * c) ≤ lam ^ n * lam ^ (2 * ℓ) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hlam1.le hlc
    calc c0 / lam ^ (2 * ℓ) * lam ^ (ℓ * c) ≤ c0 / lam ^ (2 * ℓ) * (lam ^ n * lam ^ (2 * ℓ)) := by
          gcongr
      _ = c0 * lam ^ n := by field_simp
      _ ≤ K.card := hKc

end OrderlyFriedman
