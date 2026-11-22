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
-/
import PtpLean.Towers

namespace PtpLean

/-- The number of copies of `S` the infix spends on everything except `k`. -/
def infixOverhead (b ℓ j : ℕ) : ℕ := 4 * b + 3 * ℓ + 2 * j + 14

/-- The infix. `S` is a block of base-`b` digits not starting with 0, `σ` its value; `w` is
`r = σ ^ (j σ)` copies of it, of which the last `c` make `k`. -/
theorem orderlyFriedman_infix {b : ℕ} (hb : 2 ≤ b) {S : List ℕ} (hS : S ≠ [])
    (hS0 : S.head? ≠ some 0) (hSb : ∀ d ∈ S, d < b) {j c : ℕ} (hj : 1 ≤ j)
    (hr : infixOverhead b S.length j + c = Expr.chunkValue b S ^ (j * Expr.chunkValue b S))
    {k : ℕ} (hk : 1 ≤ k) (hK : Makes b (rep S c) k)
    {x t : List ℕ} {N : ℕ} (hx : x ≠ []) (ht : t.length = k)
    (hN : (Nat.digits b N).reverse = x ++ rep S (infixOverhead b S.length j + c) ++ t) :
    OrderlyFriedman b N := by
  sorry

end PtpLean
