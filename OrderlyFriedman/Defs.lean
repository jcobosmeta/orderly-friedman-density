/-
# The statement: orderly Friedman numbers and natural density

This file is the part of the formalization a reader has to check by eye: Lean checks that the
proofs prove these statements, but not that these definitions say what the paper means. Everything
else in the project builds on the definitions below and only on them.

The rules (paper, Section 2.1). Fix a base `b`. An expression on a digit string cuts the string into
consecutive chunks, reads each chunk as a number in base `b` (no leading zero, except the single
digit `0`), and combines the chunks, in their order, with `+ - × /`, powers, brackets (the tree
structure) and unary minus. Values are rational numbers; division by zero and `0 ^ 0` are not
allowed; an exponent must be an integer (negative ones are fine: `2 ^ (-3) = 1/8`, and `0` to a
negative power is a division by zero).

`N` is an orderly Friedman number (OEIS A080035 in base 10) when some expression on the base-`b`
digits of `N`, in order, has the value `N` and uses at least two chunks (that is, at least one
binary operation; `-(-N)` does not count).
-/
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Analysis.SpecificLimits.Basic

namespace OrderlyFriedman

/-- An expression tree. Chunks hold their digits in written order (most significant first). -/
inductive Expr where
  | chunk : List ℕ → Expr
  | neg : Expr → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | pow : Expr → Expr → Expr
  deriving DecidableEq, Repr

namespace Expr

/-- The digits an expression uses, in written order. -/
def digits : Expr → List ℕ
  | chunk ds => ds
  | neg e => e.digits
  | add e f | sub e f | mul e f | div e f | pow e f => e.digits ++ f.digits

/-- The number of chunks. -/
def chunks : Expr → ℕ
  | chunk _ => 1
  | neg e => e.chunks
  | add e f | sub e f | mul e f | div e f | pow e f => e.chunks + f.chunks

/-- A chunk: a nonempty string of base-`b` digits, not starting with `0` unless it is just `0`. -/
def ValidChunk (b : ℕ) (ds : List ℕ) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < b) ∧ (ds.head? = some 0 → ds = [0])

instance (b : ℕ) (ds : List ℕ) : Decidable (ValidChunk b ds) := by
  unfold ValidChunk; infer_instance

/-- The value of a chunk: its digits read in base `b`, most significant first. (Mathlib's
`Nat.ofDigits` reads least significant first, hence the `reverse`.) -/
def chunkValue (b : ℕ) (ds : List ℕ) : ℕ := Nat.ofDigits b ds.reverse

/-- The value of an expression, or `none` when it is undefined (an invalid chunk, a division by
zero, `0 ^ 0`, `0` to a negative power, or an exponent that is not an integer). -/
def eval (b : ℕ) : Expr → Option ℚ
  | chunk ds => if ValidChunk b ds then some (chunkValue b ds) else none
  | neg e =>
    match eval b e with
    | some x => some (-x)
    | none => none
  | add e f =>
    match eval b e, eval b f with
    | some x, some y => some (x + y)
    | _, _ => none
  | sub e f =>
    match eval b e, eval b f with
    | some x, some y => some (x - y)
    | _, _ => none
  | mul e f =>
    match eval b e, eval b f with
    | some x, some y => some (x * y)
    | _, _ => none
  | div e f =>
    match eval b e, eval b f with
    | some x, some y => if y = 0 then none else some (x / y)
    | _, _ => none
  | pow e f =>
    match eval b e, eval b f with
    | some x, some y => if y.den = 1 ∧ (x ≠ 0 ∨ 0 < y.num) then some (x ^ y.num) else none
    | _, _ => none

end Expr

/-- `N` is an orderly Friedman number in base `b`: some expression with at least two chunks uses
exactly the base-`b` digits of `N`, in order, and has the value `N`. (`Nat.digits b N` lists the
digits least significant first, hence the `reverse`.) -/
def OrderlyFriedman (b N : ℕ) : Prop :=
  ∃ e : Expr, e.digits = (Nat.digits b N).reverse ∧ e.eval b = some (N : ℚ) ∧ 2 ≤ e.chunks

open Filter Topology Classical in
/-- `P` has natural density 1: the share of `n < X` with `P n` tends to 1 as `X → ∞`. -/
def HasDensityOne (P : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => (((Finset.range X).filter P).card : ℝ) / X) atTop (𝓝 1)

end OrderlyFriedman
