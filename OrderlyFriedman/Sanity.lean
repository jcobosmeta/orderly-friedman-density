/-
# Sanity checks on the definitions

Known terms of A080035 must satisfy `OrderlyFriedman 10`, and numbers that obviously can't be
terms must not. These don't prove the definitions right, but they catch the usual slips (digit
order, the leading-zero rule, the power rule).
-/
import OrderlyFriedman.Makes

namespace OrderlyFriedman
open Expr

/-- 127 = -1 + 2 ^ 7. -/
example : OrderlyFriedman 10 127 :=
  ⟨add (neg (chunk [1])) (pow (chunk [2]) (chunk [7])), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 24576 = (2 / 4) ^ (-5 - 7) × 6: fractions along the way and a negative exponent. -/
example : OrderlyFriedman 10 24576 :=
  ⟨mul (pow (div (chunk [2]) (chunk [4])) (sub (neg (chunk [5])) (chunk [7]))) (chunk [6]),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 343 = (3 + 4) ^ 3. -/
example : OrderlyFriedman 10 343 :=
  ⟨pow (add (chunk [3]) (chunk [4])) (chunk [3]), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A chunk can't start with 0: `05` is not a chunk. -/
example : (chunk [0, 5]).eval 10 = none := by decide +kernel

/-- `0 ^ 0` is undefined, and so is `0` to a negative power. -/
example : (pow (chunk [0]) (chunk [0])).eval 10 = none := by decide +kernel
example : (pow (chunk [0]) (neg (chunk [1]))).eval 10 = none := by decide +kernel

/-- An exponent must be an integer: `4 ^ (1/2)` is undefined. -/
example : (pow (chunk [4]) (div (chunk [1]) (chunk [2]))).eval 10 = none := by decide +kernel

/-- A one-digit number is never a term: two chunks need two digits. -/
example (N : ℕ) (hN : N < 10) : ¬ OrderlyFriedman 10 N := not_orderlyFriedman_of_lt hN

end OrderlyFriedman
