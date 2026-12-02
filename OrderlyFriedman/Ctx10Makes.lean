import OrderlyFriedman.Ctx10Levels

/-!
# Base 10: every valid layout is made by its digits

`val_makes`: a valid layout from phase `h` makes its value with its `len` digits of the pattern
from phase `h`, by A080035's operations. The context of a level is built around `x^E` (the
certificate's `c_makes`), a combo multiplies by `u` and adds or subtracts `v`, and a nested
level adds or subtracts `λ`.
-/

namespace OrderlyFriedman
namespace Ctx

variable {b : ℕ} {p : List ℕ}

/-- A piece depends on its phase only modulo the pattern's length. -/
theorem piece_congr {h h' : ℕ} (hh : h % p.length = h' % p.length) (L : ℕ) :
    piece p h L = piece p h' L := by
  unfold piece
  apply List.map_congr_left
  intro i _
  rw [Nat.add_mod, hh, ← Nat.add_mod]

/-- `piece_add` with the second phase unreduced. -/
theorem piece_add' (h a c : ℕ) : piece p h (a + c) = piece p h a ++ piece p (h + a) c := by
  rw [piece_add, piece_congr (Nat.mod_mod _ _)]

theorem makes_val {s : List ℕ} {q q' : ℚ} (h : Makes b s q) (e : q = q') : Makes b s q' := e ▸ h

theorem makes_digits {s s' : List ℕ} {q : ℚ} (h : Makes b s q) (e : s = s') : Makes b s' q :=
  e ▸ h

/-- `x^E` from the `x` piece and `E`'s digits. -/
theorem makes_pow {h L1 LE x E : ℕ} (hx : Makes b (piece p h L1) x) (hx0 : x ≠ 0)
    (hE : Makes b (piece p (h + L1) LE) E) :
    Makes b (piece p h (L1 + LE)) ((x : ℚ) ^ E) := by
  rw [piece_add']
  exact Makes.pow hx hE (Or.inl (by exact_mod_cast hx0))

/-- A `u` piece (or none, `u = 1`) after the core: `u T`. -/
theorem makes_u (C : Cert b p) {h M Lu u : ℕ} {T : ℚ} (hT : Makes b (piece p h M) T)
    (hu : if Lu = 0 then u = 1 else u ∈ C.U (h + M) Lu) :
    Makes b (piece p h (M + Lu)) ((u : ℚ) * T) := by
  split_ifs at hu with h0
  · subst h0; subst hu
    exact makes_val hT (by push_cast; ring)
  · rw [piece_add']
    exact makes_val (Makes.mul hT (C.u_makes _ _ _ hu)) (by ring)

/-- `± v` after `A` digits making `Q`. -/
theorem makes_pm {h A B : ℕ} {Q : ℚ} {v : ℕ} (neg : Bool) (hQ : Makes b (piece p h A) Q)
    (hv : Makes b (piece p (h + A) B) v) :
    Makes b (piece p h (A + B)) (Q + ((sgn neg v : ℤ) : ℚ)) := by
  rw [piece_add']
  cases neg
  · exact makes_val (Makes.add hQ hv) (by simp [sgn])
  · exact makes_val (Makes.sub hQ hv) (by simp [sgn]; ring)

/-- A context of class `(h, r, g, m)` around a core of `M` digits from phase `h + r`. -/
theorem makes_ctx (C : Cert b p) {h r m M U : ℕ} {Y : ℤ} {T : ℚ}
    (hT : Makes b (piece p (h + r) M) T) (hκ : (U, Y) ∈ C.C h r (h + r + M) m) :
    Makes b (piece p h (M + m)) ((U : ℚ) * T + Y) := by
  obtain ⟨i, him, hir, hf⟩ := C.c_makes _ _ _ _ _ hκ
  have hT' : Makes b (piece p (h + i) M) T := by
    rw [piece_congr (h := h + i) (h' := h + r) (by rw [Nat.add_mod, hir, ← Nat.add_mod])]
    exact hT
  have := hf _ _ hT'
  refine makes_digits this ?_
  have hm : (h + (i + M)) % p.length = (h + r + M) % p.length := by
    rw [Nat.add_assoc h r M]; exact Nat.ModEq.add_left h (Nat.ModEq.add_right M hir)
  rw [show M + m = i + M + (m - i) by omega, piece_add', piece_add', piece_congr hm]

/-- **The small kinds**: around a core making `T` from phase `h + r`, the level makes
`U T + Y`. -/
theorem Small.makes (C : Cert b p) {h M x : ℕ} {T : ℚ} {k : Small}
    (hT : Makes b (piece p (h + k.r) M) T) (hk : k.Ok C h (h + k.r + M) x) :
    Makes b (piece p h (M + k.len)) ((k.U : ℚ) * T + k.Y) := by
  cases k with
  | ident =>
    simp only [Small.r, Small.len, Small.U, Small.Y, Nat.add_zero] at hT ⊢
    exact makes_val hT (by push_cast; ring)
  | ctx r m U Y => exact makes_ctx C hT hk.1
  | combo Lu u Ly v neg =>
    obtain ⟨hu, hv, -⟩ := hk
    simp only [Small.r, Small.len, Small.U, Small.Y, Nat.add_zero] at hT hu hv ⊢
    have h1 := makes_u C hT hu
    split_ifs at hv with h0
    · subst h0; subst hv
      exact makes_val h1 (by simp [sgn])
    · rw [← Nat.add_assoc]
      exact makes_pm neg h1 (by rw [← Nat.add_assoc]; exact C.y_makes _ _ _ hv)

/-- **The nested kinds**: around a core making `T` from phase `h + r`, followed by digits making
`Λ`, the level makes `U T ± Λ`. -/
theorem Nest.makes (C : Cert b p) {h M x g Ll lv : ℕ} {T : ℚ} {k : Nest} (neg : Bool)
    (hT : Makes b (piece p (h + k.r) M) T) (hk : k.Ok C h (h + k.r + M) x)
    (hg : g = h + M + k.len) (hl : Makes b (piece p g Ll) lv) :
    Makes b (piece p h (M + k.len + Ll)) ((k.U : ℚ) * T + ((sgn neg lv : ℤ) : ℚ)) := by
  subst hg
  have h1 : Makes b (piece p h (M + k.len)) ((k.U : ℚ) * T) := by
    cases k with
    | nu Lu u =>
      simp only [Nest.r, Nest.len, Nest.U, Nat.add_zero] at hT hk ⊢
      exact makes_u C hT hk.1
    | n0 r m U =>
      simp only [Nest.r, Nest.len, Nest.U] at hT hk ⊢
      exact makes_val (makes_ctx C hT hk.1) (by push_cast; ring)
  exact makes_pm neg h1 (by rw [← Nat.add_assoc]; exact hl)

/-- The value of a step as a rational, from its exact integer form. -/
theorem stepV_rat {U x E : ℕ} {Y : ℤ}
    (hc : ((stepV U x E Y : ℕ) : ℤ) = ((U * x ^ E : ℕ) : ℤ) + Y) :
    ((stepV U x E Y : ℕ) : ℚ) = (U : ℚ) * (x : ℚ) ^ E + (Y : ℚ) := by
  have := congrArg (fun z : ℤ => (z : ℚ)) hc
  push_cast at this
  exact this

/-- **Every valid layout is made by its digits.** -/
theorem val_makes (C : Cert b p) :
    ∀ (φ : Lay) (h : ℕ), Valid C h φ → Makes b (piece p h φ.len) φ.val
  | .tower L1 x Lz z, h, hv => by
    obtain ⟨hx, hz⟩ := hv
    have := makes_pow (C.x_makes _ _ _ hx) (by have := C.x_two _ _ _ hx; omega)
      (C.za_makes _ _ _ hz)
    exact makes_val this (by simp [Lay.val])
  | .slotted L1 x Lz z k, h, hv => by
    obtain ⟨hx, hz, hk⟩ := hv
    have hx2 := C.x_two _ _ _ hx
    obtain ⟨hU, hUB, -, hY⟩ := Small.bounds hx2 hk
    obtain ⟨-, -, hc⟩ := slot_bounds hU hUB hx2 (C.x_lt _ _ _ hx) (C.zb_ge _ _ _ hz)
      (C.zb_lt _ _ _ hz) hY
    have hcore := makes_pow (C.x_makes _ _ _ hx) (by omega) (C.zb_makes _ _ _ hz)
    exact makes_val (Small.makes C hcore (by rw [← Nat.add_assoc]; exact hk)) (by simp only [Lay.val]; rw [stepV_rat hc])
  | .small L1 x E k, h, hv => by
    obtain ⟨hx, hE, hk⟩ := hv
    have hx2 := C.x_two _ _ _ hx
    obtain ⟨hl, hElo, hEhi⟩ := val_bounds C E _ hE
    obtain ⟨hU, hUB, -, hY⟩ := Small.bounds hx2 hk
    have h4 : (2 : ℤ) ^ 4096 ≤ (hi E.level : ℤ) := by
      have : 2 ^ 4096 ≤ hi E.level :=
        le_trans (le_trans two_4096_le (levels_ok _ hl).1) (le_trans hElo hEhi)
      exact_mod_cast this
    obtain ⟨-, -, hc⟩ := up_bounds hl ⟨hElo, hEhi⟩ hU hUB hx2 (C.x_lt _ _ _ hx)
      (le_trans hY.le h4)
    have hcore := makes_pow (C.x_makes _ _ _ hx) (by omega) (val_makes C E _ hE)
    exact makes_val (Small.makes C hcore (by rw [← Nat.add_assoc]; exact hk)) (by simp only [Lay.val]; rw [stepV_rat hc])
  | .nested L1 x E k neg lam, h, hv => by
    obtain ⟨hx, hE, hk, hlam, hlev⟩ := hv
    have hx2 := C.x_two _ _ _ hx
    obtain ⟨hl, hElo, hEhi⟩ := val_bounds C E _ hE
    obtain ⟨hl', -, hlhi⟩ := val_bounds C lam _ hlam
    obtain ⟨hU, hUB, -⟩ := Nest.bounds hk
    have hY : |sgn neg lam.val| ≤ (hi E.level : ℤ) := by
      rw [abs_sgn]; exact_mod_cast le_trans hlhi (hi_mono _ _ hl' hlev)
    obtain ⟨-, -, hc⟩ := up_bounds hl ⟨hElo, hEhi⟩ hU hUB hx2 (C.x_lt _ _ _ hx) hY
    have hcore := makes_pow (C.x_makes _ _ _ hx) (by omega) (val_makes C E _ hE)
    have := Nest.makes C neg hcore (by rw [← Nat.add_assoc]; exact hk) (by omega) (val_makes C lam _ hlam)
    exact makes_val this (by simp only [Lay.val]; rw [stepV_rat hc])

end Ctx
end OrderlyFriedman
