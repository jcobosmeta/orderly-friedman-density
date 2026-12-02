import OrderlyFriedman.Ctx10
import OrderlyFriedman.NestSlots

/-!
# Base 10: levels separated by size

The paper's level bounds (Lemma "level bounds", Appendix A) for the layouts of `Ctx10.lean`:
every valid layout of level `ℓ` has its value in `[lo ℓ, hi ℓ]`, the ranges are separated
(`hi ℓ < lo (ℓ + 1)`), and `hi ℓ ≤ 2^(lo ℓ / 2)`, so a nested `Y` of any level up to that of `E`
is negligible next to `x^E`. At level 1, slot-free towers lie below `2^(2^75)` and slotted values
above `2^(2^78 - 1)`, so the two kinds don't overlap.
-/

namespace OrderlyFriedman
namespace Ctx

/-! The exponents of the level-1 bounds, kept opaque so that the kernel never tries to evaluate
`2^e` for them. -/

/-- The exponent of `lo 1`. -/
irreducible_def eLo1 : ℕ := 4097
/-- The exponent of `hi 1`: slotted values are below `2^(4096 · 2^4000 + 4098)`. -/
irreducible_def eHi1 : ℕ := 4096 * 2 ^ 4000 + 4096 + 2
/-- Slotted values are at least `2^(2^78 - 1)`. -/
irreducible_def eSlot : ℕ := 2 ^ 78 - 1
/-- Slot-free towers are at most `2^(4096 · 2^63)`. -/
irreducible_def eTower : ℕ := 4096 * 2 ^ 63

/-- The lower end of level `ℓ`. -/
def lo : ℕ → ℕ
  | 0 => 0
  | 1 => 2 ^ eLo1
  | ℓ + 2 => 2 ^ (lo (ℓ + 1) - 1)

/-- The upper end of level `ℓ`. -/
def hi : ℕ → ℕ
  | 0 => 0
  | 1 => 2 ^ eHi1
  | ℓ + 2 => 2 ^ (4096 * hi (ℓ + 1) + 4096 + 2)

theorem lo_one : lo 1 = 2 ^ eLo1 := rfl
theorem hi_one : hi 1 = 2 ^ eHi1 := rfl
theorem lo_succ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : lo (ℓ + 1) = 2 ^ (lo ℓ - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rfl
theorem hi_succ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : hi (ℓ + 1) = 2 ^ (4096 * hi ℓ + 4096 + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rfl

/-- `4096 · 2^4000 + 4098 ≤ 2^4096`: level 1 is well inside its range. -/
theorem hi_one_exp : eHi1 ≤ 2 ^ 4097 / 2 := by
  have e : 2 ^ 4097 / 2 = 2 ^ 96 * 2 ^ 4000 := by
    rw [show 4097 = 96 + 4000 + 1 by norm_num, pow_succ, Nat.mul_div_cancel _ (by norm_num),
      pow_add]
  have gen : ∀ c, 2 ^ 13 ≤ c → 4096 * c + 4096 + 2 ≤ 2 ^ 96 * c := fun c hc => by
    have h1 : 4096 * c + 4096 + 2 ≤ 4097 * c := by norm_num at hc; omega
    exact le_trans h1 (Nat.mul_le_mul_right c (by norm_num))
  rw [eHi1_def, e]
  exact gen _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem big_4097 : 2 * 4096 + 8 ≤ 2 ^ eLo1 := by
  rw [eLo1_def]
  exact le_trans (by norm_num : 2 * 4096 + 8 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem two_4096_le : (2 : ℕ) ^ 4096 ≤ 2 ^ eLo1 := by
  rw [eLo1_def]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- **The levels are separated**: at every level `ℓ ≥ 1`, `2^4097 ≤ lo ℓ` and
`hi ℓ ≤ 2^(lo ℓ / 2)`. -/
theorem levels_ok (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 2 ^ eLo1 ≤ lo ℓ ∧ hi ℓ ≤ 2 ^ (lo ℓ / 2) := by
  induction ℓ with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨le_of_eq lo_one.symm, ?_⟩
      rw [lo_one, hi_one]
      apply Nat.pow_le_pow_right (by norm_num)
      have := hi_one_exp
      rw [← eLo1_def] at this
      exact this
    · obtain ⟨hz, hh⟩ := ih hk
      have ha : 2 * 4096 + 8 ≤ lo k := le_trans big_4097 hz
      have hlo := lo_succ k hk
      have hhi := hi_succ k hk
      have hgrow : lo k ≤ 2 ^ (lo k - 1) := by
        have := Nat.lt_two_pow_self (n := lo k - 1); omega
      refine ⟨by rw [hlo]; omega, ?_⟩
      rw [hhi, hlo]
      exact Nat.pow_le_pow_right (by norm_num) (level_sep hh (NestCert.big_of_large ha))

theorem lo_le_succ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : lo ℓ ≤ lo (ℓ + 1) := by
  rw [lo_succ ℓ hℓ]
  have := Nat.lt_two_pow_self (n := lo ℓ - 1)
  omega

theorem lo_mono : ∀ k j, 1 ≤ j → j ≤ k → lo j ≤ lo k
  | 0, j, h1, h2 => absurd h1 (by omega)
  | k + 1, j, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact le_rfl
    · exact le_trans (lo_mono k j h1 (by omega)) (lo_le_succ k (by omega))

/-- Level bounds are increasing: `hi j ≤ hi k` for `1 ≤ j ≤ k`. -/
theorem hi_mono : ∀ k j, 1 ≤ j → j ≤ k → hi j ≤ hi k
  | 0, j, h1, h2 => absurd h1 (by omega)
  | k + 1, j, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact le_rfl
    · refine le_trans (hi_mono k j h1 (by omega)) ?_
      rw [hi_succ k (by omega)]
      have h3 : hi k < 2 ^ hi k := Nat.lt_two_pow_self
      exact le_trans h3.le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem hi_lt_lo_succ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : hi ℓ < lo (ℓ + 1) := by
  obtain ⟨hz, hsep⟩ := levels_ok ℓ hℓ
  have ha := le_trans big_4097 hz
  rw [lo_succ ℓ hℓ]
  exact lt_of_le_of_lt hsep (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- A value lies in one level's range only. -/
theorem level_eq {ℓ ℓ' v : ℕ} (h1 : 1 ≤ ℓ) (h1' : 1 ≤ ℓ')
    (hv : lo ℓ ≤ v ∧ v ≤ hi ℓ) (hv' : lo ℓ' ≤ v ∧ v ≤ hi ℓ') : ℓ = ℓ' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hi_lt_lo_succ ℓ h1
    have := lo_mono ℓ' (ℓ + 1) (by omega) hlt
    omega
  · have := hi_lt_lo_succ ℓ' h1'
    have := lo_mono ℓ (ℓ' + 1) (by omega) hlt
    omega

/-! ### One step -/

theorem stepV_eq {U x E : ℕ} {Y : ℤ} (h : 0 ≤ ((U * x ^ E : ℕ) : ℤ) + Y) :
    ((stepV U x E Y : ℕ) : ℤ) = ((U * x ^ E : ℕ) : ℤ) + Y := Int.toNat_of_nonneg h

/-- `U x^E + Y ≤ 2^(B c + B + 2)` for `U, x < 2^B`, `E ≤ c` and `|Y| ≤ 2^B`. -/
theorem step_upper {B c E U x : ℕ} {Y : ℤ} (hUB : U < 2 ^ B) (hxB : x < 2 ^ B) (hE : E ≤ c)
    (hY : |Y| ≤ 2 ^ B) : ((U * x ^ E : ℕ) : ℤ) + Y ≤ 2 ^ (B * c + B + 2) := by
  have hxE : x ^ E ≤ (2 ^ B) ^ c := by
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rcases Nat.eq_zero_or_pos E with rfl | hE0
      · simp only [pow_zero]; exact Nat.one_le_pow _ _ (by positivity)
      · rw [zero_pow (by omega)]; exact Nat.zero_le _
    · exact le_trans (Nat.pow_le_pow_left hxB.le E)
        (Nat.pow_le_pow_right (by positivity) hE)
  have hUx : U * x ^ E ≤ 2 ^ (B * c + B) := by
    calc U * x ^ E ≤ 2 ^ B * (2 ^ B) ^ c := Nat.mul_le_mul hUB.le hxE
      _ = 2 ^ (B * c + B) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hBB : (2 : ℕ) ^ B ≤ 2 ^ (B * c + B) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (B * c + B) + 2 ^ (B * c + B) ≤ 2 ^ (B * c + B + 2) := by
    rw [pow_add 2 (B * c + B) 2]; omega
  have hY' := (abs_le.mp hY).2
  have e1 : ((U * x ^ E : ℕ) : ℤ) ≤ 2 ^ (B * c + B) := by exact_mod_cast hUx
  have e2 : ((2 : ℕ) ^ B : ℤ) ≤ 2 ^ (B * c + B) := by exact_mod_cast hBB
  have e3 : ((2 ^ (B * c + B) + 2 ^ (B * c + B) : ℕ) : ℤ) ≤ 2 ^ (B * c + B + 2) := by
    exact_mod_cast h4
  push_cast at e2 e3
  linarith

/-- **One level up**: around `E` of level `ℓ`, with `1 ≤ U < 2^4096`, `2 ≤ x < 2^4096` and
`|Y| ≤ hi ℓ`, the value `U x^E + Y` is of level `ℓ + 1` (and `stepV` is exact). -/
theorem up_bounds {ℓ E U x : ℕ} {Y : ℤ} (hℓ : 1 ≤ ℓ) (hE : lo ℓ ≤ E ∧ E ≤ hi ℓ) (hU : 1 ≤ U)
    (hUB : U < 2 ^ 4096) (hx : 2 ≤ x) (hxB : x < 2 ^ 4096) (hY : |Y| ≤ hi ℓ) :
    lo (ℓ + 1) ≤ stepV U x E Y ∧ stepV U x E Y ≤ hi (ℓ + 1) ∧
      ((stepV U x E Y : ℕ) : ℤ) = ((U * x ^ E : ℕ) : ℤ) + Y := by
  obtain ⟨hz, hsep⟩ := levels_ok ℓ hℓ
  have ha := le_trans big_4097 hz
  have hb : hi ℓ < 2 ^ (lo ℓ - 1) :=
    lt_of_le_of_lt hsep (Nat.pow_lt_pow_right (by norm_num) (by omega))
  obtain ⟨hl, hu⟩ := level_step (B := 4096) (by norm_num) (by omega) hE.1 hE.2 hU hUB hx hxB hY hb
  have h0 : (0 : ℤ) ≤ ((U * x ^ E : ℕ) : ℤ) + Y := le_trans (by positivity) hl
  have hc := stepV_eq h0
  rw [lo_succ ℓ hℓ, hi_succ ℓ hℓ]
  refine ⟨?_, ?_, hc⟩
  · have : ((2 ^ (lo ℓ - 1) : ℕ) : ℤ) ≤ ((stepV U x E Y : ℕ) : ℤ) := by rw [hc]; exact_mod_cast hl
    exact_mod_cast this
  · have : ((stepV U x E Y : ℕ) : ℤ) ≤ ((2 ^ (4096 * hi ℓ + 4096 + 2) : ℕ) : ℤ) := by
      rw [hc]; exact_mod_cast hu
    exact_mod_cast this

/-- Slot-free towers lie in `[2^4097, 2^(4096 · 2^63)]`. -/
theorem tower_bounds {x z : ℕ} (hx : 2 ≤ x) (hxB : x < 2 ^ 4096) (hz : 4097 ≤ z)
    (hz' : z < 2 ^ 63) : 2 ^ eLo1 ≤ x ^ z ∧ x ^ z ≤ 2 ^ eTower := by
  constructor
  · rw [eLo1_def]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hz) (Nat.pow_le_pow_left hx z)
  · have key : ∀ w, z ≤ w → x ^ z ≤ 2 ^ (4096 * w) := fun w hw =>
      calc x ^ z ≤ (2 ^ 4096) ^ w :=
            le_trans (Nat.pow_le_pow_left hxB.le z) (Nat.pow_le_pow_right (by positivity) hw)
        _ = 2 ^ (4096 * w) := by rw [← pow_mul]
    rw [eTower_def]
    exact key _ hz'.le

/-- Slotted level-1 values, with the bounds as variables: `a ≤ z ≤ c`. -/
theorem slot_bounds_gen {a c U x z : ℕ} {Y : ℤ} (ha : 4096 < a - 1) (hU : 1 ≤ U)
    (hUB : U < 2 ^ 4096) (hx : 2 ≤ x) (hxB : x < 2 ^ 4096) (hz : a ≤ z) (hzc : z ≤ c)
    (hzb : z ≤ 2 ^ 4096) (hY : |Y| < 2 ^ 4096) :
    2 ^ (a - 1) ≤ stepV U x z Y ∧ stepV U x z Y ≤ 2 ^ (4096 * c + 4096 + 2) ∧
      ((stepV U x z Y : ℕ) : ℤ) = ((U * x ^ z : ℕ) : ℤ) + Y := by
  have hb : (2 : ℕ) ^ 4096 < 2 ^ (a - 1) := Nat.pow_lt_pow_right (by norm_num) ha
  have hY' : |Y| ≤ ((2 ^ 4096 : ℕ) : ℤ) := by push_cast; exact hY.le
  obtain ⟨hl, -⟩ := level_step (B := 4096) (a := a) (b := 2 ^ 4096) (by norm_num)
    (by omega) hz hzb hU hUB hx hxB hY' hb
  have h0 : (0 : ℤ) ≤ ((U * x ^ z : ℕ) : ℤ) + Y := le_trans (by positivity) hl
  have hc := stepV_eq h0
  have hu := step_upper (B := 4096) (c := c) hUB hxB hzc (by push_cast at hY'; exact hY')
  refine ⟨?_, ?_, hc⟩
  · have : ((2 ^ (a - 1) : ℕ) : ℤ) ≤ ((stepV U x z Y : ℕ) : ℤ) := by
      rw [hc]; exact_mod_cast hl
    exact_mod_cast this
  · have : ((stepV U x z Y : ℕ) : ℤ) ≤ ((2 ^ (4096 * c + 4096 + 2) : ℕ) : ℤ) := by
      rw [hc]; exact_mod_cast hu
    exact_mod_cast this

/-- Slotted level-1 values lie in `[2^(2^78 - 1), hi 1]`. -/
theorem slot_bounds {U x z : ℕ} {Y : ℤ} (hU : 1 ≤ U) (hUB : U < 2 ^ 4096) (hx : 2 ≤ x)
    (hxB : x < 2 ^ 4096) (hz : 2 ^ 78 ≤ z) (hz' : z < 2 ^ 4000) (hY : |Y| < 2 ^ 4096) :
    2 ^ eSlot ≤ stepV U x z Y ∧ stepV U x z Y ≤ hi 1 ∧
      ((stepV U x z Y : ℕ) : ℤ) = ((U * x ^ z : ℕ) : ℤ) + Y := by
  have hzb : z ≤ 2 ^ 4096 :=
    le_trans hz'.le (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [hi_one, eSlot_def, eHi1_def]
  exact slot_bounds_gen (by norm_num) hU hUB hx hxB hz hz'.le hzb hY

/-- Slot-free towers are below slotted values. -/
theorem tower_lt_slot : (2 : ℕ) ^ eTower < 2 ^ eSlot := by
  apply Nat.pow_lt_pow_right (by norm_num)
  rw [eTower_def, eSlot_def]; norm_num

theorem tower_le_hi : (2 : ℕ) ^ eTower ≤ hi 1 := by
  rw [hi_one]
  apply Nat.pow_le_pow_right (by norm_num)
  have gen : ∀ w c, w ≤ c → 4096 * w ≤ 4096 * c + 4096 + 2 := fun w c h => by
    have := Nat.mul_le_mul_left 4096 h; omega
  rw [eTower_def, eHi1_def]
  exact gen _ _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem lo_one_le_slot : lo 1 ≤ 2 ^ eSlot := by
  rw [lo_one]; apply Nat.pow_le_pow_right (by norm_num); rw [eSlot_def, eLo1_def]; norm_num

/-! ### The kinds' parts -/

variable {b : ℕ} {p : List ℕ}

theorem abs_sgn (neg : Bool) (v : ℕ) : |sgn neg v| = v := by
  cases neg <;> simp [sgn]

/-- A small kind's `U` and `Y`: `1 ≤ U < 2^4096`, `x ∤ U`, `|Y| < 2^4096`. -/
theorem Small.bounds {C : Cert b p} {h g x : ℕ} {k : Small} (hx : 2 ≤ x) (hk : k.Ok C h g x) :
    1 ≤ k.U ∧ k.U < 2 ^ 4096 ∧ ¬ x ∣ k.U ∧ |k.Y| < 2 ^ 4096 := by
  cases k with
  | ident =>
    refine ⟨le_rfl, Nat.one_lt_two_pow (by norm_num), ?_, by simp [Small.Y]⟩
    simp only [Small.U, Nat.dvd_one]; omega
  | ctx r m U Y =>
    obtain ⟨hκ, hd⟩ := hk
    exact ⟨C.c_one _ _ _ _ _ hκ, C.c_lt _ _ _ _ _ hκ, hd, C.c_ylt _ _ _ _ _ hκ⟩
  | combo Lu u Ly v neg =>
    obtain ⟨hu, hv, hd⟩ := hk
    simp only [Small.U, Small.Y, abs_sgn]
    refine ⟨?_, ?_, hd, ?_⟩
    · split_ifs at hu with h0
      · omega
      · exact C.u_one _ _ _ hu
    · split_ifs at hu with h0
      · rw [hu]; norm_num
      · exact C.u_lt _ _ _ hu
    · split_ifs at hv with h0
      · rw [hv]; norm_num
      · exact_mod_cast C.y_lt _ _ _ hv

/-- A nested kind's `U`: `1 ≤ U < 2^4096`, `x ∤ U`. -/
theorem Nest.bounds {C : Cert b p} {h g x : ℕ} {k : Nest} (hk : k.Ok C h g x) :
    1 ≤ k.U ∧ k.U < 2 ^ 4096 ∧ ¬ x ∣ k.U := by
  cases k with
  | nu Lu u =>
    obtain ⟨hu, hd⟩ := hk
    simp only [Nest.U]
    refine ⟨?_, ?_, hd⟩
    · split_ifs at hu with h0
      · omega
      · exact C.u_one _ _ _ hu
    · split_ifs at hu with h0
      · rw [hu]; norm_num
      · exact C.u_lt _ _ _ hu
  | n0 r m U =>
    obtain ⟨hκ, hd⟩ := hk
    exact ⟨C.c_one _ _ _ _ _ hκ, C.c_lt _ _ _ _ _ hκ, hd⟩

/-! ### Every valid layout lies in its level's range -/

/-- **Level bounds**: a valid layout of level `ℓ` has `1 ≤ ℓ` and its value in `[lo ℓ, hi ℓ]`. -/
theorem val_bounds (C : Cert b p) :
    ∀ (φ : Lay) (h : ℕ), Valid C h φ → 1 ≤ φ.level ∧ lo φ.level ≤ φ.val ∧ φ.val ≤ hi φ.level
  | .tower L1 x Lz z, h, hv => by
    obtain ⟨hx, hz⟩ := hv
    obtain ⟨h1, h2⟩ := tower_bounds (C.x_two _ _ _ hx) (C.x_lt _ _ _ hx) (C.za_ge _ _ _ hz)
      (C.za_lt _ _ _ hz)
    exact ⟨le_rfl, h1, le_trans h2 tower_le_hi⟩
  | .slotted L1 x Lz z k, h, hv => by
    obtain ⟨hx, hz, hk⟩ := hv
    have hx2 := C.x_two _ _ _ hx
    obtain ⟨hU, hUB, -, hY⟩ := Small.bounds hx2 hk
    obtain ⟨h1, h2, -⟩ := slot_bounds hU hUB hx2 (C.x_lt _ _ _ hx) (C.zb_ge _ _ _ hz)
      (C.zb_lt _ _ _ hz) hY
    exact ⟨le_rfl, le_trans lo_one_le_slot h1, h2⟩
  | .small L1 x E k, h, hv => by
    obtain ⟨hx, hE, hk⟩ := hv
    obtain ⟨hl, hElo, hEhi⟩ := val_bounds C E _ hE
    have hx2 := C.x_two _ _ _ hx
    obtain ⟨hU, hUB, -, hY⟩ := Small.bounds hx2 hk
    have h4 : (2 : ℤ) ^ 4096 ≤ (hi E.level : ℤ) := by
      have : 2 ^ 4096 ≤ hi E.level :=
        le_trans (le_trans two_4096_le (levels_ok _ hl).1) (le_trans hElo hEhi)
      exact_mod_cast this
    obtain ⟨h1, h2, -⟩ := up_bounds hl ⟨hElo, hEhi⟩ hU hUB hx2 (C.x_lt _ _ _ hx)
      (le_trans hY.le h4)
    exact ⟨by simp [Lay.level], h1, h2⟩
  | .nested L1 x E k neg lam, h, hv => by
    obtain ⟨hx, hE, hk, hlam, hlev⟩ := hv
    obtain ⟨hl, hElo, hEhi⟩ := val_bounds C E _ hE
    obtain ⟨hl', -, hlhi⟩ := val_bounds C lam _ hlam
    have hx2 := C.x_two _ _ _ hx
    obtain ⟨hU, hUB, -⟩ := Nest.bounds hk
    have hY : |sgn neg lam.val| ≤ (hi E.level : ℤ) := by
      rw [abs_sgn]; exact_mod_cast le_trans hlhi (hi_mono _ _ hl' hlev)
    obtain ⟨h1, h2, -⟩ := up_bounds hl ⟨hElo, hEhi⟩ hU hUB hx2 (C.x_lt _ _ _ hx) hY
    exact ⟨by simp [Lay.level], h1, h2⟩

end Ctx
end OrderlyFriedman
