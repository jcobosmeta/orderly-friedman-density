import OrderlyFriedman.Towers
import OrderlyFriedman.Makes

/-!
# Base 10: layouts with contexts

The family the base-10 proof counts (the paper's Section 6.4; `sequences/A080035/operators.md`,
section 2, in the main repository), as a Lean type, with its values and chains.

* A certificate (`Ctx.Cert`) holds what the computation fixes: for each piece (phase `h`,
  length `L`) the values used as `x`, `u`, `y` and as level-1 exponents (`ZA` slot-free, `ZB`
  slotted), and for each context class `(h, r, g, m)` a set of contexts `(U, Y)`, the maps
  `T ↦ U T + Y` that a pre part (from phase `h`, length `≡ r`) and a post part (from phase `g`)
  of total length `m` make around a tower. Each set comes with what the proof needs of it: its
  members are made by their digits, lie below `2^4096` (contexts too), `x` is not a perfect power,
  `U ≥ 1`, and the exponent ranges.
* A layout (`Ctx.Lay`) is one reading of a run of digits, as in operators.md: a slot-free tower
  `x^z` (level 1), or `U x^E + Y` around a lower-level exponent `E` (or a slotted `z` at level 1),
  with `(U, Y)` from one of five kinds: none (`U = 1`, `Y = 0`), a context, a combo of a `u` and a
  `y` piece after `E`, or a nested `±λ` after a `u` piece or after a context with `Y = 0`.
* `Valid C h φ`: the layout `φ` reads digits from phase `h` with the certificate's members, the
  condition `x ∤ U` at every level, and a nested `λ` of level at most that of `E`.
* `chain φ`: the numbers a layout is built from (`x`, `U`, `Y`, and the chains of `E` and of a
  nested `λ`), without its cut points. Two valid layouts with equal values have equal chains
  (`Ctx10Decode.lean`), which is what lets the computation count colliding pairs by chains.

Layouts carry their cut points (piece lengths, context class), so one value may have several
layouts; the second moment allows that.
-/

namespace OrderlyFriedman
namespace Ctx

/-- **What the base-10 computation fixes**, for the pattern `p` in base `b`, with the properties
the proof uses. Sets are indexed by phase and length (by the phase as a natural number; the
computation's sets depend on it modulo `|p|`). -/
structure Cert (b : ℕ) (p : List ℕ) where
  /-- `x` values of a piece: not perfect powers. -/
  X : ℕ → ℕ → Finset ℕ
  /-- `u` values of a piece. -/
  U : ℕ → ℕ → Finset ℕ
  /-- `y` values of a piece (used with either sign). -/
  Y : ℕ → ℕ → Finset ℕ
  /-- Slot-free level-1 exponents. -/
  ZA : ℕ → ℕ → Finset ℕ
  /-- Slotted level-1 exponents. -/
  ZB : ℕ → ℕ → Finset ℕ
  /-- Contexts `(U, Y)` of the class `(h, r, g, m)`. -/
  C : ℕ → ℕ → ℕ → ℕ → Finset (ℕ × ℤ)
  x_makes : ∀ h L, ∀ x ∈ X h L, Makes b (piece p h L) x
  x_two : ∀ h L, ∀ x ∈ X h L, 2 ≤ x
  x_lt : ∀ h L, ∀ x ∈ X h L, x < 2 ^ 4096
  x_notpow : ∀ h L, ∀ x ∈ X h L, ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x
  u_makes : ∀ h L, ∀ u ∈ U h L, Makes b (piece p h L) u
  u_one : ∀ h L, ∀ u ∈ U h L, 1 ≤ u
  u_lt : ∀ h L, ∀ u ∈ U h L, u < 2 ^ 4096
  y_makes : ∀ h L, ∀ v ∈ Y h L, Makes b (piece p h L) v
  y_lt : ∀ h L, ∀ v ∈ Y h L, v < 2 ^ 4096
  za_makes : ∀ h L, ∀ z ∈ ZA h L, Makes b (piece p h L) z
  za_ge : ∀ h L, ∀ z ∈ ZA h L, 4097 ≤ z
  za_lt : ∀ h L, ∀ z ∈ ZA h L, z < 2 ^ 63
  zb_makes : ∀ h L, ∀ z ∈ ZB h L, Makes b (piece p h L) z
  zb_ge : ∀ h L, ∀ z ∈ ZB h L, 2 ^ 78 ≤ z
  zb_lt : ∀ h L, ∀ z ∈ ZB h L, z < 2 ^ 4000
  /-- A context is made around any tower: for some pre length `i ≡ r` (at most `m`), the pre
  part, the tower's digits and the post part make `U T + Y` whenever the tower's digits make
  `T`. -/
  c_makes : ∀ h r g m, ∀ κ ∈ C h r g m, ∃ i ≤ m, i % p.length = r % p.length ∧
    ∀ (t : List ℕ) (T : ℚ), Makes b t T →
      Makes b (piece p h i ++ t ++ piece p g (m - i)) ((κ.1 : ℚ) * T + κ.2)
  c_one : ∀ h r g m, ∀ κ ∈ C h r g m, 1 ≤ κ.1
  c_lt : ∀ h r g m, ∀ κ ∈ C h r g m, κ.1 < 2 ^ 4096
  c_ylt : ∀ h r g m, ∀ κ ∈ C h r g m, |κ.2| < 2 ^ 4096

/-- The kinds with a small `Y` (below `2^4096`): none, a context of class `(·, r, ·, m)`, or a
combo of a `u` piece of length `Lu` and a `y` piece of length `Ly` after `E` (length `0`: absent,
`u = 1`, `v = 0`). -/
inductive Small where
  | ident
  | ctx (r m U : ℕ) (Y : ℤ)
  | combo (Lu u Ly v : ℕ) (neg : Bool)
  deriving DecidableEq

/-- The nested kinds, followed by `±λ`: a `u` piece of length `Lu` (`0`: absent, `u = 1`), or a
context with `Y = 0` of class `(·, r, ·, m)`. -/
inductive Nest where
  | nu (Lu u : ℕ)
  | n0 (r m U : ℕ)
  deriving DecidableEq

/-- `±v`. -/
def sgn (neg : Bool) (v : ℕ) : ℤ := if neg then -(v : ℤ) else v

namespace Small

/-- The pre length modulo the pattern (no pre part: `0`). -/
def r : Small → ℕ
  | ctx r _ _ _ => r
  | _ => 0

/-- Digits outside `x | E`. -/
def len : Small → ℕ
  | ident => 0
  | ctx _ m _ _ => m
  | combo Lu _ Ly _ _ => Lu + Ly

def U : Small → ℕ
  | ident => 1
  | ctx _ _ U _ => U
  | combo _ u _ _ _ => u

def Y : Small → ℤ
  | ident => 0
  | ctx _ _ _ Y => Y
  | combo _ _ _ v neg => sgn neg v

end Small

namespace Nest

def r : Nest → ℕ
  | n0 r _ _ => r
  | _ => 0

/-- Digits outside `x | E` and `λ`. -/
def len : Nest → ℕ
  | nu Lu _ => Lu
  | n0 _ m _ => m

def U : Nest → ℕ
  | nu _ u => u
  | n0 _ _ U => U

end Nest

/-- **A layout**: a slot-free tower (`x` piece of length `L1`, `z` piece of length `Lz`); a
slotted level 1 `U x^z + Y`; `U x^E + Y` around a layout `E`; or `U x^E ± λ` with a nested
layout `λ`. -/
inductive Lay where
  | tower (L1 x Lz z : ℕ)
  | slotted (L1 x Lz z : ℕ) (k : Small)
  | small (L1 x : ℕ) (E : Lay) (k : Small)
  | nested (L1 x : ℕ) (E : Lay) (k : Nest) (neg : Bool) (lam : Lay)
  deriving DecidableEq

/-- A step value `U x^E + Y` (positive in every use, so taken as a natural number). -/
def stepV (U x E : ℕ) (Y : ℤ) : ℕ := (((U * x ^ E : ℕ) : ℤ) + Y).toNat

/-- The numbers a layout is built from, level by level. -/
inductive Chain where
  | tower (x z : ℕ)
  | slotted (x U : ℕ) (Y : ℤ) (z : ℕ)
  | small (x U : ℕ) (Y : ℤ) (E : Chain)
  | nested (x U : ℕ) (neg : Bool) (E lam : Chain)
  deriving DecidableEq

namespace Lay

/-- The number of digits. -/
def len : Lay → ℕ
  | tower L1 _ Lz _ => L1 + Lz
  | slotted L1 _ Lz _ k => L1 + Lz + k.len
  | small L1 _ E k => L1 + E.len + k.len
  | nested L1 _ E k _ lam => L1 + E.len + k.len + lam.len

def level : Lay → ℕ
  | tower .. => 1
  | slotted .. => 1
  | small _ _ E _ => E.level + 1
  | nested _ _ E _ _ _ => E.level + 1

def val : Lay → ℕ
  | tower _ x _ z => x ^ z
  | slotted _ x _ z k => stepV k.U x z k.Y
  | small _ x E k => stepV k.U x E.val k.Y
  | nested _ x E k neg lam => stepV k.U x E.val (sgn neg lam.val)

def chain : Lay → Chain
  | tower _ x _ z => .tower x z
  | slotted _ x _ z k => .slotted x k.U k.Y z
  | small _ x E k => .small x k.U k.Y E.chain
  | nested _ x E k neg lam => .nested x k.U neg E.chain lam.chain

end Lay

variable {b : ℕ} {p : List ℕ}

/-- A small kind around `x`, for a level from phase `h` whose post part starts at phase `g`. -/
def Small.Ok (C : Cert b p) (h g x : ℕ) : Small → Prop
  | .ident => True
  | .ctx r m U Y => (U, Y) ∈ C.C h r g m ∧ ¬ x ∣ U
  | .combo Lu u Ly v _ => (if Lu = 0 then u = 1 else u ∈ C.U g Lu) ∧
      (if Ly = 0 then v = 0 else v ∈ C.Y (g + Lu) Ly) ∧ ¬ x ∣ u

/-- A nested kind around `x`, for a level from phase `h` whose post part starts at phase `g`. -/
def Nest.Ok (C : Cert b p) (h g x : ℕ) : Nest → Prop
  | .nu Lu u => (if Lu = 0 then u = 1 else u ∈ C.U g Lu) ∧ ¬ x ∣ u
  | .n0 r m U => (U, 0) ∈ C.C h r g m ∧ ¬ x ∣ U

/-- **A valid layout from phase `h`**: every member from the certificate's set for its piece,
`x ∤ U` at every level, and a nested `λ` of level at most that of `E`. The `x` piece starts at
phase `h + r` (`r` the pre length modulo the pattern), the post part right after `E`, and a
nested `λ` right after the post part (the pre part's true length `i ≡ r` is the context's). -/
def Valid (C : Cert b p) : ℕ → Lay → Prop
  | h, .tower L1 x Lz z => x ∈ C.X h L1 ∧ z ∈ C.ZA (h + L1) Lz
  | h, .slotted L1 x Lz z k => x ∈ C.X (h + k.r) L1 ∧ z ∈ C.ZB (h + k.r + L1) Lz ∧
      k.Ok C h (h + k.r + L1 + Lz) x
  | h, .small L1 x E k => x ∈ C.X (h + k.r) L1 ∧ Valid C (h + k.r + L1) E ∧
      k.Ok C h (h + k.r + L1 + E.len) x
  | h, .nested L1 x E k _ lam => x ∈ C.X (h + k.r) L1 ∧ Valid C (h + k.r + L1) E ∧
      k.Ok C h (h + k.r + L1 + E.len) x ∧ Valid C (h + L1 + E.len + k.len) lam ∧
      lam.level ≤ E.level

end Ctx
end OrderlyFriedman
