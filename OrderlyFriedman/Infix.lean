/-
# Brand's infix, digits in order

Let `S` be a block of `ℓ` digits with value `σ`, and `w` the block of `r` copies of `S`. If the
last `c` copies make a positive integer `k`, then every number whose digits are
`x · w · t`, with `x` nonempty and `t` exactly `k` digits, is an orderly Friedman number:

  `N = (x × b^(ℓ r) + W) × b^k + t`,  where `W = σ (b^(ℓ r) - 1) / (b^ℓ - 1)` is the value of `w`.

The copies of `S` in `w`, read left to right, make the pieces of this formula:
`b^(ℓ r)` (from `b`, `ℓ`, `r`), then `W` (from `σ`, `b^(ℓ r)`, `1`, `b^ℓ`, `1`), then `b`, then `k`.
Small constants come from a few copies: `S / S = 1`, `(S + … + S) / S = m` with `m` copies on top.

**A change from the paper (Section 3).** There `r = σ · r₀` is written as `σ + σ + … + σ`, which
costs `2 r₀` copies, a fixed share of `w`; that is why the paper needs the digit budget
`λ ^ ((S - 2) / S) > b` and the doubled block `357357`. Here `r = σ ^ (j σ)` is written as
`S ^ (S + … + S)` with `j + 1` copies. Then the copies not used for `k` number
`4 b + 3 ℓ + 2 j + 14`, a vanishing share of `r`, and any growth rate above `b` is enough.

The infix itself (`orderlyFriedman_infix_q`) takes any copy count `R` that `q` copies make, at an
overhead of `4 b + 3 ℓ + 2 q + 12` copies. Written in base `b`, any `R` costs `O(b log R)` copies
(`Reduction.lean`), so the block can have any length; that is what a count holding only along a
subsequence of lengths needs (base 10).
-/
import OrderlyFriedman.Towers
import Mathlib.Tactic.LinearCombination

namespace OrderlyFriedman
open Expr

/-! ### Runs of copies -/

theorem rep_add (S : List ℕ) (m n : ℕ) : rep S (m + n) = rep S m ++ rep S n := by
  rw [rep, rep, rep, List.replicate_add, List.flatten_append]

theorem rep_one (S : List ℕ) : rep S 1 = S := by simp [rep]

theorem length_rep (S : List ℕ) (c : ℕ) : (rep S c).length = S.length * c := by
  simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate, mul_comm]

theorem mem_rep {S : List ℕ} {c d : ℕ} (h : d ∈ rep S c) : d ∈ S := by
  simp only [rep, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨_, rfl⟩, hl⟩ := h
  exact hl

/-- The value of joined strings: the first one shifted by the length of the second. -/
theorem chunkValue_append (b : ℕ) (u v : List ℕ) :
    chunkValue b (u ++ v) = chunkValue b u * b ^ v.length + chunkValue b v := by
  simp only [chunkValue, List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

/-- `n` copies of `S` (value `σ`, `ℓ` digits) are worth `σ (b^(ℓ n) - 1) / (b^ℓ - 1)`. -/
theorem chunkValue_rep (b : ℕ) (S : List ℕ) (n : ℕ) :
    (chunkValue b (rep S n) : ℚ) * ((b : ℚ) ^ S.length - 1) =
      chunkValue b S * ((b : ℚ) ^ (S.length * n) - 1) := by
  induction n with
  | zero => simp [rep, chunkValue]
  | succ n ih =>
    rw [rep_add, rep_one, chunkValue_append]
    push_cast
    rw [Nat.mul_succ, pow_add]
    linear_combination (b : ℚ) ^ S.length * ih

/-- A block that doesn't start with 0 has a positive value. -/
theorem chunkValue_pos {b : ℕ} (hb : 2 ≤ b) {S : List ℕ} (hS : S ≠ [])
    (hS0 : S.head? ≠ some 0) : 0 < chunkValue b S := by
  obtain ⟨d, S', rfl⟩ := List.exists_cons_of_ne_nil hS
  have hd : d ≠ 0 := by simpa using hS0
  simp only [chunkValue, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_reverse]
  have : 0 < b ^ S'.length * d := Nat.mul_pos (pow_pos (by omega) _) (Nat.pos_of_ne_zero hd)
  omega

/-! ### Constants from copies of `S` -/

section Constants

variable {b : ℕ} {S : List ℕ} (hS : S ≠ []) (hS0 : S.head? ≠ some 0) (hSb : ∀ d ∈ S, d < b)
include hS hS0 hSb

/-- One copy makes `σ`. -/
theorem makes_copy : Makes b (rep S 1) (chunkValue b S) := by
  rw [rep_one]
  exact Makes.chunk ⟨hS, hSb, fun h => absurd h hS0⟩

/-- `m ≥ 1` copies make `m σ`: `S + S + … + S`. -/
theorem makes_sum : ∀ m, 1 ≤ m → Makes b (rep S m) (m * chunkValue b S)
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using makes_copy hS hS0 hSb
  | m + 2, _ => by
    have := (makes_sum (m + 1) (by omega)).add (makes_copy hS hS0 hSb)
    rw [← rep_add] at this
    convert this using 1
    push_cast
    ring

variable (hb : 2 ≤ b)
include hb

omit hSb in
theorem chunkValue_ne_zero : (chunkValue b S : ℚ) ≠ 0 := by
  exact_mod_cast (chunkValue_pos hb hS hS0).ne'

/-- `m + 1` copies make `m`: `(S + … + S) / S`, with `m` copies on top. -/
theorem makes_nat {m : ℕ} (hm : 1 ≤ m) : Makes b (rep S (m + 1)) m := by
  have := (makes_sum hS hS0 hSb m hm).div (makes_copy hS hS0 hSb)
    (chunkValue_ne_zero hS hS0 hb)
  rw [← rep_add] at this
  convert this using 1
  rw [mul_div_assoc, div_self (chunkValue_ne_zero hS hS0 hb), mul_one]

/-- Two copies make 1: `S / S`. -/
theorem makes_one : Makes b (rep S 2) 1 := by
  simpa using makes_nat hS hS0 hSb hb (m := 1) le_rfl

/-- `1 + j` copies make `r = σ ^ (j σ)`: `S ^ (S + … + S)`. -/
theorem makes_r {j : ℕ} (hj : 1 ≤ j) :
    Makes b (rep S (1 + j)) ((chunkValue b S ^ (j * chunkValue b S) : ℕ) : ℚ) := by
  have he : Makes b (rep S j) ((j * chunkValue b S : ℕ) : ℚ) := by
    push_cast
    exact makes_sum hS hS0 hSb j hj
  have := (makes_copy hS hS0 hSb).pow he (Or.inl (chunkValue_ne_zero hS hS0 hb))
  rw [← rep_add] at this
  push_cast
  exact this

end Constants

/-! ### The infix -/

/-- The number of copies of `S` the infix spends on everything except `k`, when `q` copies make
the copy count `R`. -/
def infixOverheadQ (b ℓ q : ℕ) : ℕ := 4 * b + 3 * ℓ + 2 * q + 12

/-- The infix, for any copy count `R` that `q` copies make. `S` is a block of base-`b` digits not
starting with 0, `σ` its value; `w` is `R` copies of it, of which the last `c` make `k`. -/
theorem orderlyFriedman_infix_q {b : ℕ} (hb : 2 ≤ b) {S : List ℕ} (hS : S ≠ [])
    (hS0 : S.head? ≠ some 0) (hSb : ∀ d ∈ S, d < b) {q R c : ℕ}
    (hRq : Makes b (rep S q) (R : ℚ)) (hr : infixOverheadQ b S.length q + c = R)
    {k : ℕ} (hk : 1 ≤ k) (hK : Makes b (rep S c) k)
    {x t : List ℕ} {N : ℕ} (hx : x ≠ []) (ht : t.length = k)
    (hN : (Nat.digits b N).reverse = x ++ rep S (infixOverheadQ b S.length q + c) ++ t) :
    OrderlyFriedman b N := by
  set ℓ := S.length with hℓ
  set σ := chunkValue b S with hσ
  have hℓ1 : 1 ≤ ℓ := List.length_pos_iff.mpr hS
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hden : (b : ℚ) ^ ℓ - 1 ≠ 0 := by
    have : (1 : ℚ) < (b : ℚ) ^ ℓ := one_lt_pow₀ (by exact_mod_cast hb) (by omega)
    linarith
  -- the digits of `N` are base-`b` digits
  have hdig : ∀ d ∈ x ++ rep S (infixOverheadQ b ℓ q + c) ++ t, d < b := by
    rw [← hN]
    intro d hd
    exact Nat.digits_lt_base (by omega) (List.mem_reverse.mp hd)
  have hxb : ∀ d ∈ x, d < b := fun d hd => hdig d (by simp [hd])
  have htb : ∀ d ∈ t, d < b := fun d hd => hdig d (by simp [hd])
  have htne : t ≠ [] := by
    intro h
    rw [h] at ht
    simp at ht
    omega
  -- the pieces, left to right: x, then b^(ℓ R), W, b and k from the copies, then t
  have hB := makes_nat hS hS0 hSb hb (m := b) (by omega)
  have hL := makes_nat hS hS0 hSb hb (m := ℓ) hℓ1
  have hA : Makes b (rep S ((b + 1) + ((ℓ + 1) + q))) ((b : ℚ) ^ (ℓ * R)) := by
    have hLR : Makes b (rep S ((ℓ + 1) + q)) ((ℓ * R : ℕ) : ℚ) := by
      have := hL.mul hRq
      rw [← rep_add] at this
      push_cast
      exact this
    have := hB.pow hLR (Or.inl hbq)
    rw [← rep_add] at this
    exact this
  have hBl : Makes b (rep S ((b + 1) + (ℓ + 1))) ((b : ℚ) ^ ℓ) := by
    have := hB.pow hL (Or.inl hbq)
    rw [← rep_add] at this
    exact this
  have h1 := makes_one hS hS0 hSb hb
  have hW : Makes b (rep S (1 + ((b + 1 + (ℓ + 1 + q)) + 2) + ((b + 1 + (ℓ + 1)) + 2)))
      (σ * ((b : ℚ) ^ (ℓ * R) - 1) / ((b : ℚ) ^ ℓ - 1)) := by
    have := ((makes_copy hS hS0 hSb).mul (hA.sub h1)).div (hBl.sub h1) hden
    simp only [← rep_add] at this
    exact this
  have hBk : Makes b (rep S ((b + 1) + c)) ((b : ℚ) ^ k) := by
    have := hB.pow hK (Or.inl hbq)
    rw [← rep_add] at this
    exact this
  have hE := (((Makes.self x hx hxb).mul hA).add hW).mul hBk
  apply orderlyFriedman_of_add hE (Makes.self t htne htb)
  · -- the value: N = (x b^(ℓ R) + W) b^k + t
    have hNv : (N : ℚ) = chunkValue b (x ++ rep S (infixOverheadQ b ℓ q + c) ++ t) := by
      rw [← hN]
      simp [chunkValue, Nat.ofDigits_digits]
    rw [hNv, chunkValue_append, chunkValue_append, length_rep, ht, hr]
    have hWv := chunkValue_rep b S R
    rw [← hℓ, ← hσ] at hWv
    have hWv' : (chunkValue b (rep S R) : ℚ) = σ * ((b : ℚ) ^ (ℓ * R) - 1) / ((b : ℚ) ^ ℓ - 1) :=
      (eq_div_iff hden).mpr hWv
    push_cast
    rw [hWv']
  · -- the digits: x, then the copies in order, then t
    have hsplit : rep S (infixOverheadQ b ℓ q + c) =
        rep S (b + 1 + (ℓ + 1 + q)) ++
          (rep S (1 + ((b + 1 + (ℓ + 1 + q)) + 2) + ((b + 1 + (ℓ + 1)) + 2)) ++
            rep S ((b + 1) + c)) := by
      rw [← rep_add, ← rep_add]
      congr 1
      unfold infixOverheadQ
      omega
    rw [hN, hsplit]
    simp only [List.append_assoc]

/-- The number of copies of `S` the infix spends on everything except `k`, with `R = σ ^ (j σ)`. -/
def infixOverhead (b ℓ j : ℕ) : ℕ := 4 * b + 3 * ℓ + 2 * j + 14

/-- The infix with `r = σ ^ (j σ)` copies, of which the last `c` make `k`: `1 + j` copies make `r`
(`S ^ (S + … + S)`). -/
theorem orderlyFriedman_infix {b : ℕ} (hb : 2 ≤ b) {S : List ℕ} (hS : S ≠ [])
    (hS0 : S.head? ≠ some 0) (hSb : ∀ d ∈ S, d < b) {j c : ℕ} (hj : 1 ≤ j)
    (hr : infixOverhead b S.length j + c = chunkValue b S ^ (j * chunkValue b S))
    {k : ℕ} (hk : 1 ≤ k) (hK : Makes b (rep S c) k)
    {x t : List ℕ} {N : ℕ} (hx : x ≠ []) (ht : t.length = k)
    (hN : (Nat.digits b N).reverse = x ++ rep S (infixOverhead b S.length j + c) ++ t) :
    OrderlyFriedman b N := by
  have hO : infixOverhead b S.length j = infixOverheadQ b S.length (1 + j) := by
    unfold infixOverhead infixOverheadQ; omega
  rw [hO] at hr hN
  exact orderlyFriedman_infix_q hb hS hS0 hSb (makes_r hS hS0 hSb hb hj) hr hk hK hx ht hN

end OrderlyFriedman
