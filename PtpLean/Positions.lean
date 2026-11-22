/-
# From many positions to density 1

Fix a window `w` of `m` digits and a set `K` of positions. Suppose every number whose digits read
`x · w · t`, with `x` nonempty and `t` exactly `k` digits for some `k ∈ K`, has the property `P`.
If `K` is large next to `m b^(m+1)` (up to the factor `ε`), then all but a share of about `ε` of
the numbers have `P`. If this holds for every `ε > 0`, then `P` has density 1.

Proof idea (paper, Lemma 3.2). Positions in one residue class mod `m` are at least `m` apart, so
their windows don't overlap; one class holds at least `|K| / m` positions. Among the numbers
below `b^D`, the share whose disjoint windows all miss `w` is `(1 - b^(-m))^|K'|`, at most
`b^m / |K'|`. Every number below `X` with at least `max K + m + 1` digits is among them, and
`b^D ≤ b X` for the right `D`. No probability is needed: it is a count of digit strings.
-/
import PtpLean.Defs

namespace PtpLean

/-- Density 1 from windows: `w` must be a nonempty string of base-`b` digits. -/
theorem hasDensityOne_of_windows {b : ℕ} (hb : 2 ≤ b) {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (w : List ℕ) (K : Finset ℕ),
      w ≠ [] ∧ (∀ d ∈ w, d < b) ∧
      (b : ℝ) ^ (w.length + 1) * w.length ≤ ε * K.card ∧
      ∀ k ∈ K, ∀ (x t : List ℕ) (N : ℕ), x ≠ [] → t.length = k →
        (Nat.digits b N).reverse = x ++ w ++ t → P N) :
    HasDensityOne P := by
  sorry

end PtpLean
