/-
# What a digit string makes

`Makes b ds q`: some expression on exactly the digits `ds` has the value `q`. The lemmas say
that joining two strings combines their values (`s ++ t` makes `x + y` when `s` makes `x` and `t`
makes `y`, and so on), which is all the constructions need.
-/
import OrderlyFriedman.Defs

namespace OrderlyFriedman
open Expr

/-- Every expression has at least one chunk. -/
theorem Expr.one_le_chunks (e : Expr) : 1 ≤ e.chunks := by
  induction e <;> simp only [chunks] <;> omega

/-- An expression with a value has at most as many chunks as digits (each chunk has a digit). -/
theorem Expr.chunks_le_length (b : ℕ) (e : Expr) (q : ℚ) (h : e.eval b = some q) :
    e.chunks ≤ e.digits.length := by
  induction e generalizing q with
  | chunk ds =>
    simp only [eval] at h
    split_ifs at h with hv
    cases ds with
    | nil => exact absurd rfl hv.1
    | cons d ds => simp [chunks, digits]
  | neg e ih =>
    simp only [eval] at h
    cases hx : eval b e with
    | none => simp [hx] at h
    | some x => simpa [chunks, digits] using ih x hx
  | add e f ihe ihf | sub e f ihe ihf | mul e f ihe ihf | div e f ihe ihf | pow e f ihe ihf =>
    simp only [eval] at h
    cases hx : eval b e with
    | none => simp [hx] at h
    | some x =>
      cases hy : eval b f with
      | none => simp [hx, hy] at h
      | some y =>
        simp only [chunks, digits, List.length_append]
        exact Nat.add_le_add (ihe x hx) (ihf y hy)

/-- `ds` makes `q` in base `b`: some expression on exactly the digits `ds` has the value `q`. -/
def Makes (b : ℕ) (ds : List ℕ) (q : ℚ) : Prop :=
  ∃ e : Expr, e.digits = ds ∧ e.eval b = some q

namespace Makes

variable {b : ℕ} {s t : List ℕ} {x y : ℚ}

theorem chunk {ds : List ℕ} (h : ValidChunk b ds) : Makes b ds (chunkValue b ds) :=
  ⟨.chunk ds, rfl, by simp [eval, h]⟩

theorem neg (hs : Makes b s x) : Makes b s (-x) := by
  obtain ⟨e, hd, he⟩ := hs
  exact ⟨.neg e, hd, by simp [eval, he]⟩

theorem add (hs : Makes b s x) (ht : Makes b t y) : Makes b (s ++ t) (x + y) := by
  obtain ⟨e, hd, he⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  exact ⟨.add e f, by simp [digits, hd, hf], by simp [eval, he, hf']⟩

theorem sub (hs : Makes b s x) (ht : Makes b t y) : Makes b (s ++ t) (x - y) := by
  obtain ⟨e, hd, he⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  exact ⟨.sub e f, by simp [digits, hd, hf], by simp [eval, he, hf']⟩

theorem mul (hs : Makes b s x) (ht : Makes b t y) : Makes b (s ++ t) (x * y) := by
  obtain ⟨e, hd, he⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  exact ⟨.mul e f, by simp [digits, hd, hf], by simp [eval, he, hf']⟩

theorem div (hs : Makes b s x) (ht : Makes b t y) (hy : y ≠ 0) : Makes b (s ++ t) (x / y) := by
  obtain ⟨e, hd, he⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  exact ⟨.div e f, by simp [digits, hd, hf], by simp [eval, he, hf', hy]⟩

/-- A power with a natural-number exponent (`0 ^ 0` excluded). -/
theorem pow {n : ℕ} (hs : Makes b s x) (ht : Makes b t n) (h0 : x ≠ 0 ∨ 0 < n) :
    Makes b (s ++ t) (x ^ n) := by
  obtain ⟨e, hd, he⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  refine ⟨.pow e f, by simp [digits, hd, hf], ?_⟩
  simp only [eval, he, hf']
  simp only [Rat.den_natCast, Rat.num_natCast, zpow_natCast, true_and]
  rcases h0 with h | h
  · simp [h]
  · simp [h]

/-- Any nonempty digit string makes its own value: leading zeros are chunks of their own,
`0 + 0 + … + y`. -/
theorem self (t : List ℕ) (ht : t ≠ []) (hd : ∀ d ∈ t, d < b) : Makes b t (chunkValue b t) := by
  induction t with
  | nil => exact absurd rfl ht
  | cons d t ih =>
    by_cases hd0 : d = 0 ∧ t ≠ []
    · obtain ⟨rfl, ht'⟩ := hd0
      have h0 : Makes b [0] (chunkValue b [0]) :=
        chunk ⟨by simp, by simpa using hd 0 (by simp), by simp⟩
      have := h0.add (ih ht' fun d hd' => hd d (List.mem_cons_of_mem _ hd'))
      simpa [chunkValue, Nat.ofDigits_append] using this
    · refine chunk ⟨ht, hd, ?_⟩
      intro h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simp only [ne_eq, true_and, not_not] at hd0
      simp [hd0]

end Makes

/-- `N` is an orderly Friedman number as soon as its digits split into two strings whose values
add up to `N` (each side is an expression with at least one chunk). -/
theorem orderlyFriedman_of_add {b N : ℕ} {s t : List ℕ} {x y : ℚ} (hs : Makes b s x)
    (ht : Makes b t y) (hN : (N : ℚ) = x + y) (hd : s ++ t = (Nat.digits b N).reverse) :
    OrderlyFriedman b N := by
  obtain ⟨e, he, he'⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  refine ⟨.add e f, by simp [digits, he, hf, hd], by simp [eval, he', hf', hN], ?_⟩
  have := e.one_le_chunks
  have := f.one_le_chunks
  simp only [chunks]
  omega

/-- A number with fewer than two digits is never a term. -/
theorem not_orderlyFriedman_of_lt {b N : ℕ} (hN : N < b) : ¬ OrderlyFriedman b N := by
  rintro ⟨e, hd, he, hc⟩
  have h1 := Expr.chunks_le_length b e N he
  rw [hd, List.length_reverse] at h1
  have : (Nat.digits b N).length ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · rw [Nat.digits_of_lt b N hpos.ne' hN]
      simp
  omega

end OrderlyFriedman
