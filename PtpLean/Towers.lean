/-
# Brand's towers: many distinct integers from one digit string

Cut a run of the repeated pattern `p` into pieces, take from each piece one value from a
certified set (integers ≥ 2 that are not perfect powers), and stack them into a tower
`x₁ ^ x₂ ^ … ^ x_t`. Different cuttings give different integers:

* the base `x₁` of the tower and its exponent can be read back, because every integer ≥ 2 is
  `x ^ e` for exactly one `x` that is not a perfect power;
* the length of the first piece can be read back from `x₁`, because the sets of one phase are
  disjoint across lengths.

So a run of `n` digits makes at least `count h n` distinct positive integers, where `count`
is computed from the sizes of the sets alone (a small table of numbers).

Paper, Section 5.1. One difference: the paper asks the values to be "new" (not made by a shorter
piece from the same phase); all the argument uses is that the sets of one phase are disjoint.
-/
import PtpLean.Makes
import Mathlib.Algebra.BigOperators.Intervals

namespace PtpLean

/-- The piece of the repeated pattern `p` that starts at phase `h` and has length `L`. -/
def piece (p : List ℕ) (h L : ℕ) : List ℕ :=
  (List.range L).map fun i => p.getD ((h + i) % p.length) 0

/-- `c` copies of the block `S`, joined. -/
def rep (S : List ℕ) (c : ℕ) : List ℕ := (List.replicate c S).flatten

/-- A run of whole copies of the pattern is a piece of phase 0. -/
theorem piece_zero_mul (p : List ℕ) (c : ℕ) : piece p 0 (p.length * c) = rep p c := by
  sorry

/-- The data behind Brand's count for the pattern `p` in base `b`: for each phase `h` and length
`1 ≤ L ≤ maxLen`, a set `X h L` of values the piece makes, all at least 2, none a perfect power,
and disjoint across lengths for the same phase. `Q h L` is a lower bound for the size of
`X h L`; the count below is computed from `Q` alone. -/
structure TowerCert (b : ℕ) (p : List ℕ) where
  X : ℕ → ℕ → Finset ℕ
  Q : ℕ → ℕ → ℕ
  maxLen : ℕ
  Q_le : ∀ h L, 1 ≤ L → L ≤ maxLen → Q h L ≤ (X h L).card
  makes : ∀ h L, ∀ x ∈ X h L, Makes b (piece p h L) x
  two_le : ∀ h L, ∀ x ∈ X h L, 2 ≤ x
  not_pow : ∀ h L, ∀ x ∈ X h L, ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x
  disjoint : ∀ h L L', ∀ x ∈ X h L, x ∈ X h L' → L = L'

/-- Rows `n, n - 1, …, 0` of the layout counts, computed by dynamic programming. Row `m` lists,
for each phase `h < P`, the number of layouts of the `m` digits from phase `h` with pieces of
length 1 to `M` and `Q h L` choices for a piece of phase `h` and length `L`. Row 0 is all 1 (the
empty layout). Written with structural recursion so that the kernel can evaluate it. -/
def countTable (Q : ℕ → ℕ → ℕ) (P M : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.replicate P 1]
  | n + 1 =>
    let T := countTable Q P M n
    ((List.range P).map fun h =>
      ((List.range (min M (n + 1))).map fun i =>
        Q h (i + 1) * (T.getD i []).getD ((h + i + 1) % P) 0).sum) :: T

/-- The number of layouts of the `n` digits from phase `h`. -/
def count (Q : ℕ → ℕ → ℕ) (P M h n : ℕ) : ℕ := ((countTable Q P M n).headD []).getD h 0

/-- The recursion behind `count`: choose the length `L` of the first piece and its value. -/
theorem count_succ (Q : ℕ → ℕ → ℕ) {P : ℕ} (hP : 0 < P) (M : ℕ) {h : ℕ} (hh : h < P) (n : ℕ) :
    count Q P M h (n + 1) =
      ∑ L ∈ Finset.Icc 1 (min M (n + 1)), Q h L * count Q P M ((h + L) % P) (n + 1 - L) := by
  sorry

/-- Layouts concatenate: when the first `n₁` digits end on phase 0, layouts of the first part and
of the rest combine. -/
theorem count_mul_le (Q : ℕ → ℕ → ℕ) {P : ℕ} (hP : 0 < P) (M : ℕ) {h : ℕ} (hh : h < P)
    (n₁ n₂ : ℕ) (hend : (h + n₁) % P = 0) :
    count Q P M h n₁ * count Q P M 0 n₂ ≤ count Q P M h (n₁ + n₂) := by
  sorry

/-- Every integer ≥ 2 is `x ^ e` for one `x` that is not a perfect power: if `x ^ e = x' ^ e'`
with `x, x'` not perfect powers and `e, e' ≥ 1`, then `x = x'` and `e = e'`. -/
theorem pow_inj_of_not_pow {x x' e e' : ℕ} (hx : 2 ≤ x) (hx' : 2 ≤ x')
    (hxp : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x) (hxp' : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x')
    (he : 1 ≤ e) (he' : 1 ≤ e') (h : x ^ e = x' ^ e') : x = x' ∧ e = e' := by
  sorry

/-- Brand's lemma, counting form: the `n` digits from phase `h` make at least `count h n`
distinct integers, all at least 2. -/
theorem TowerCert.exists_values {b : ℕ} {p : List ℕ} (C : TowerCert b p) (hP : 0 < p.length)
    {h : ℕ} (hh : h < p.length) {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : Finset ℕ, count C.Q p.length C.maxLen h n ≤ T.card ∧
      ∀ t ∈ T, 2 ≤ t ∧ Makes b (piece p h n) t := by
  sorry

end PtpLean
