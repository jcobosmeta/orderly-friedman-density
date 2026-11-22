/-
# Base 5: the certificate and the count

Pattern `234` (value 69 in base 5), pieces of 1 to 6 digits. `Q5 h L` is the number of values
the certificate uses for the piece of phase `h` and length `L`: the counts of the paper
(Section 5.1), from `python -m ptp.orderly_check 5 234 6`.

The layout count then beats `5 ^ n` from about 650 digits on; at 900 digits it is 1.8 times
`5 ^ 900`. That single comparison is all the computation the base-5 proof needs, besides
checking the certificate's values.

To do: the sets `X h L` themselves, one witness expression per value (exported from Python,
checked by Lean), and the proofs of the certificate's properties.
-/
import PtpLean.Towers

namespace PtpLean

/-- The pattern: `234`, repeated. -/
def pat5 : List ℕ := [2, 3, 4]

/-- Values per piece: phase `h` (start at `2`, `3` or `4`) and length `L`. -/
def Q5 : ℕ → ℕ → ℕ
  | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 14 | 0, 4 => 80 | 0, 5 => 663 | 0, 6 => 4433
  | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 18 | 1, 4 => 89 | 1, 5 => 676 | 1, 6 => 4727
  | 2, 1 => 0 | 2, 2 => 3 | 2, 3 => 15 | 2, 4 => 83 | 2, 5 => 576 | 2, 6 => 4762
  | _, _ => 0

/-- The certificate (the sets and their proofs are still to come). -/
def cert5 : TowerCert 5 pat5 where
  X := sorry
  Q := Q5
  maxLen := 6
  Q_le := sorry
  makes := sorry
  two_le := sorry
  not_pow := sorry
  disjoint := sorry

/-- The only computation: 900 digits of `234…` have more layouts than `5 ^ 900`. -/
theorem count5_900 : 5 ^ 900 < count Q5 3 6 0 900 := by
  decide +kernel

/-- And 3 digits have at least one (so runs of whole copies always do). -/
theorem count5_3 : 1 ≤ count Q5 3 6 0 3 := by
  decide +kernel

end PtpLean
