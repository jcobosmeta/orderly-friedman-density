import OrderlyFriedman.Ctx10Makes

/-!
# Base 10: decoding with contexts and levels

The paper's Theorem A.4 ("decoding with levels") for the layouts of `Ctx10.lean`: **two valid
layouts with equal values have equal chains** (`decode`), given Matveev's theorem
(`MatveevRational`, a hypothesis here, as everywhere in this project).

* The level is read off the size (`Ctx10Levels.lean`); at level 1, slot-free towers lie below
  slotted values.
* Slot-free towers: `x^z = x'^z'` with `x, x'` not perfect powers (`pow_inj_of_not_pow`).
* Slotted level 1: `U x^z + Y = U' x'^z' + Y'` with `z, z' ≥ 2^78` and everything below `2^4096`:
  Matveev at the sharp threshold `2^78` (`matveev_threshold_4096`) gives `U x^z = U' x'^z'`,
  then the products (`decode_products`, needing `x ∤ U`).
* Levels `ℓ + 1 ≥ 2`: `E, E' ≥ lo ℓ ≥ 2^4097` and `|Y|, |Y'| ≤ hi ℓ ≤ 2^(lo ℓ / 2)`, so Matveev
  (`nestDecoder4096`) and the products give `x`, `E`, `U` and `Y`. A small `Y` (below `2^4096`)
  can't equal a nested `±λ` (at least `2^4097`); two nested ones have the same sign and `λ`.
  Induction on `E` and `λ` gives the rest of the chain.
-/

namespace OrderlyFriedman
namespace Ctx

variable {b : ℕ} {p : List ℕ}

/-- What one level `ℓ + 1 ≥ 2` gives the decoder: `E` of level `ℓ`, `x` not a perfect power,
`1 ≤ U < 2^4096` with `x ∤ U`, and `|Y| ≤ hi ℓ`. -/
structure StepInfo (ℓ x U E : ℕ) (Y : ℤ) : Prop where
  hl : 1 ≤ ℓ
  hE : lo ℓ ≤ E ∧ E ≤ hi ℓ
  hx : 2 ≤ x
  hxB : x < 2 ^ 4096
  hxp : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x
  hU : 1 ≤ U
  hUB : U < 2 ^ 4096
  hd : ¬ x ∣ U
  hY : |Y| ≤ hi ℓ

theorem two_4097_le_lo {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ^ 4097 ≤ lo ℓ := by
  have := (levels_ok ℓ hℓ).1
  rw [eLo1_def] at this
  exact this

/-- **Decoding one level `ℓ + 1 ≥ 2`.** -/
theorem step_eq (hM : MatveevRational) {ℓ x x' U U' E E' : ℕ} {Y Y' : ℤ}
    (I : StepInfo ℓ x U E Y) (I' : StepInfo ℓ x' U' E' Y')
    (heq : stepV U x E Y = stepV U' x' E' Y') : x = x' ∧ E = E' ∧ U = U' ∧ Y = Y' := by
  obtain ⟨-, -, hc⟩ := up_bounds I.hl I.hE I.hU I.hUB I.hx I.hxB I.hY
  obtain ⟨-, -, hc'⟩ := up_bounds I'.hl I'.hE I'.hU I'.hUB I'.hx I'.hxB I'.hY
  obtain ⟨-, hsep⟩ := levels_ok ℓ I.hl
  have h4097 := two_4097_le_lo I.hl
  set D := nestDecoder4096 hM
  set lo1 := lo ℓ with hlo1
  have hlo4 : 4 ≤ lo1 :=
    le_trans (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))) h4097
  have hYT : ∀ {Z : ℤ}, |Z| ≤ hi ℓ → |Z| < 2 ^ (lo1 / 2 + 1) := by
    intro Z hZ
    have : (hi ℓ : ℤ) ≤ 2 ^ (lo1 / 2) := by exact_mod_cast hsep
    have : (2 : ℤ) ^ (lo1 / 2) < 2 ^ (lo1 / 2 + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hEth : D.Eth ≤ lo1 := le_trans D.hz h4097
  have hprod : x ^ E * U = x' ^ E' * U' := by
    refine decode_sums (B := 4096) (T := lo1 / 2 + 1) D.hf D.hfa (E₀ := lo1) (by omega)
      (fun E hE => D.hthr _ E (by omega) (le_trans hEth hE))
      I.hx I'.hx I.hxB I'.hxB I.hU I'.hU I.hUB I'.hUB (hYT I.hY) (hYT I'.hY) I.hE.1 I'.hE.1 ?_
    rw [mul_comm (x ^ E), mul_comm (x' ^ E'), ← hc, ← hc', heq]
  have hB2 : 4096 ^ 2 ≤ lo1 := le_trans D.hzB h4097
  obtain ⟨h1, h2, h3⟩ := decode_products I.hx I'.hx I.hxB I'.hxB I.hxp I'.hxp I.hU I'.hU I.hUB
    I'.hUB I.hd I'.hd (le_trans hB2 I.hE.1) (le_trans hB2 I'.hE.1) hprod
  subst h1; subst h2; subst h3
  refine ⟨rfl, rfl, rfl, ?_⟩
  have : ((stepV U x E Y : ℕ) : ℤ) = ((stepV U x E Y' : ℕ) : ℤ) := by rw [heq]
  rw [hc, hc'] at this
  linarith

set_option maxRecDepth 200000 in
/-- **Decoding a slotted level 1.** -/
theorem slot_eq (hM : MatveevRational) {x x' U U' z z' : ℕ} {Y Y' : ℤ}
    (hx : 2 ≤ x) (hxB : x < 2 ^ 4096) (hxp : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x)
    (hx' : 2 ≤ x') (hxB' : x' < 2 ^ 4096) (hxp' : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x')
    (hU : 1 ≤ U) (hUB : U < 2 ^ 4096) (hd : ¬ x ∣ U)
    (hU' : 1 ≤ U') (hUB' : U' < 2 ^ 4096) (hd' : ¬ x' ∣ U')
    (hz : 2 ^ 78 ≤ z) (hzB : z < 2 ^ 4000) (hz' : 2 ^ 78 ≤ z') (hzB' : z' < 2 ^ 4000)
    (hY : |Y| < 2 ^ 4096) (hY' : |Y'| < 2 ^ 4096)
    (heq : stepV U x z Y = stepV U' x' z' Y') : x = x' ∧ z = z' ∧ U = U' ∧ Y = Y' := by
  obtain ⟨-, -, hc⟩ := slot_bounds hU hUB hx hxB hz hzB hY
  obtain ⟨-, -, hc'⟩ := slot_bounds hU' hUB' hx' hxB' hz' hzB' hY'
  have hprod : x ^ z * U = x' ^ z' * U' := by
    refine decode_sums (B := 4096) (T := 4096) (linFormBound_of_matveev hM (by norm_num))
      (matveevF_antitone (by norm_num)) (E₀ := 2 ^ 78) (by norm_num)
      (fun E hE => matveev_threshold_4096 E hE)
      hx hx' hxB hxB' hU hU' hUB hUB' hY hY' hz hz' ?_
    rw [mul_comm (x ^ z), mul_comm (x' ^ z'), ← hc, ← hc', heq]
  have hB2 : 4096 ^ 2 ≤ 2 ^ 78 := by norm_num
  obtain ⟨h1, h2, h3⟩ := decode_products hx hx' hxB hxB' hxp hxp' hU hU' hUB hUB' hd hd'
    (le_trans hB2 hz) (le_trans hB2 hz') hprod
  subst h1; subst h2; subst h3
  refine ⟨rfl, rfl, rfl, ?_⟩
  have : ((stepV U x z Y : ℕ) : ℤ) = ((stepV U x z Y' : ℕ) : ℤ) := by rw [heq]
  rw [hc, hc'] at this
  linarith

/-- Two valid layouts with equal values have the same level. -/
theorem same_level (C : Cert b p) {φ φ' : Lay} {h h' : ℕ} (hv : Valid C h φ)
    (hv' : Valid C h' φ') (heq : φ.val = φ'.val) : φ.level = φ'.level := by
  obtain ⟨a1, a2, a3⟩ := val_bounds C φ h hv
  obtain ⟨b1, b2, b3⟩ := val_bounds C φ' h' hv'
  exact level_eq a1 b1 ⟨a2, a3⟩ ⟨heq ▸ b2, heq ▸ b3⟩

theorem small_info (C : Cert b p) {h L1 x : ℕ} {E : Lay} {k : Small}
    (hv : Valid C h (.small L1 x E k)) : StepInfo E.level x k.U E.val k.Y := by
  obtain ⟨hx, hE, hk⟩ := hv
  obtain ⟨hl, hElo, hEhi⟩ := val_bounds C E _ hE
  have hx2 := C.x_two _ _ _ hx
  obtain ⟨hU, hUB, hd, hY⟩ := Small.bounds hx2 hk
  have h4 : (2 : ℤ) ^ 4096 ≤ (hi E.level : ℤ) := by
    have : 2 ^ 4096 ≤ hi E.level :=
      le_trans (le_trans two_4096_le (levels_ok _ hl).1) (le_trans hElo hEhi)
    exact_mod_cast this
  exact ⟨hl, ⟨hElo, hEhi⟩, hx2, C.x_lt _ _ _ hx, C.x_notpow _ _ _ hx, hU, hUB, hd,
    le_trans hY.le h4⟩

theorem nested_info (C : Cert b p) {h L1 x : ℕ} {E lam : Lay} {k : Nest} {neg : Bool}
    (hv : Valid C h (.nested L1 x E k neg lam)) :
    StepInfo E.level x k.U E.val (sgn neg lam.val) := by
  obtain ⟨hx, hE, hk, hlam, hlev⟩ := hv
  obtain ⟨hl, hElo, hEhi⟩ := val_bounds C E _ hE
  obtain ⟨hl', -, hlhi⟩ := val_bounds C lam _ hlam
  obtain ⟨hU, hUB, hd⟩ := Nest.bounds hk
  have hY : |sgn neg lam.val| ≤ (hi E.level : ℤ) := by
    rw [abs_sgn]; exact_mod_cast le_trans hlhi (hi_mono _ _ hl' hlev)
  exact ⟨hl, ⟨hElo, hEhi⟩, C.x_two _ _ _ hx, C.x_lt _ _ _ hx, C.x_notpow _ _ _ hx, hU, hUB, hd,
    hY⟩

/-- A nested `λ` is at least `2^4097`. -/
theorem lam_big (C : Cert b p) {h : ℕ} {lam : Lay} (hv : Valid C h lam) : 2 ^ 4097 ≤ lam.val := by
  obtain ⟨hl, hlo, -⟩ := val_bounds C lam h hv
  exact le_trans (two_4097_le_lo hl) hlo

theorem sgn_inj {n n' : Bool} {v v' : ℕ} (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (h : sgn n v = sgn n' v') : n = n' ∧ v = v' := by
  cases n <;> cases n' <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨rfl, by exact_mod_cast h⟩
  · omega
  · omega
  · exact ⟨rfl, by exact_mod_cast neg_inj.mp h⟩

/-- **Decoding with contexts and levels**: two valid layouts (from any phases) with equal values
have equal chains. -/
theorem decode (hM : MatveevRational) (C : Cert b p) :
    ∀ (φ : Lay) (h : ℕ) (φ' : Lay) (h' : ℕ), Valid C h φ → Valid C h' φ' →
      φ.val = φ'.val → φ.chain = φ'.chain
  | .tower L1 x Lz z, h, .tower L1' x' Lz' z', h', hv, hv', heq => by
    obtain ⟨hx, hz⟩ := hv
    obtain ⟨hx', hz'⟩ := hv'
    have hz1 : 1 ≤ z := le_trans (by norm_num) (C.za_ge _ _ _ hz)
    have hz1' : 1 ≤ z' := le_trans (by norm_num) (C.za_ge _ _ _ hz')
    obtain ⟨rfl, rfl⟩ := pow_inj_of_not_pow (C.x_notpow _ _ _ hx) (C.x_notpow _ _ _ hx') hz1 hz1'
      heq
    rfl
  | .tower L1 x Lz z, h, .slotted L1' x' Lz' z' k', h', hv, hv', heq => by
    exfalso
    obtain ⟨hx, hz⟩ := hv
    obtain ⟨hx', hz', hk'⟩ := hv'
    obtain ⟨-, h1⟩ := tower_bounds (C.x_two _ _ _ hx) (C.x_lt _ _ _ hx) (C.za_ge _ _ _ hz)
      (C.za_lt _ _ _ hz)
    obtain ⟨hU, hUB, -, hY⟩ := Small.bounds (C.x_two _ _ _ hx') hk'
    obtain ⟨h2, -, -⟩ := slot_bounds hU hUB (C.x_two _ _ _ hx') (C.x_lt _ _ _ hx')
      (C.zb_ge _ _ _ hz') (C.zb_lt _ _ _ hz') hY
    have := tower_lt_slot
    simp only [Lay.val] at heq
    omega
  | .slotted L1 x Lz z k, h, .tower L1' x' Lz' z', h', hv, hv', heq => by
    exfalso
    obtain ⟨hx, hz, hk⟩ := hv
    obtain ⟨hx', hz'⟩ := hv'
    obtain ⟨-, h1⟩ := tower_bounds (C.x_two _ _ _ hx') (C.x_lt _ _ _ hx') (C.za_ge _ _ _ hz')
      (C.za_lt _ _ _ hz')
    obtain ⟨hU, hUB, -, hY⟩ := Small.bounds (C.x_two _ _ _ hx) hk
    obtain ⟨h2, -, -⟩ := slot_bounds hU hUB (C.x_two _ _ _ hx) (C.x_lt _ _ _ hx)
      (C.zb_ge _ _ _ hz) (C.zb_lt _ _ _ hz) hY
    have := tower_lt_slot
    simp only [Lay.val] at heq
    omega
  | .slotted L1 x Lz z k, h, .slotted L1' x' Lz' z' k', h', hv, hv', heq => by
    obtain ⟨hx, hz, hk⟩ := hv
    obtain ⟨hx', hz', hk'⟩ := hv'
    obtain ⟨hU, hUB, hd, hY⟩ := Small.bounds (C.x_two _ _ _ hx) hk
    obtain ⟨hU', hUB', hd', hY'⟩ := Small.bounds (C.x_two _ _ _ hx') hk'
    obtain ⟨rfl, rfl, h3, h4⟩ := slot_eq hM (C.x_two _ _ _ hx) (C.x_lt _ _ _ hx)
      (C.x_notpow _ _ _ hx) (C.x_two _ _ _ hx') (C.x_lt _ _ _ hx') (C.x_notpow _ _ _ hx')
      hU hUB hd hU' hUB' hd' (C.zb_ge _ _ _ hz) (C.zb_lt _ _ _ hz) (C.zb_ge _ _ _ hz')
      (C.zb_lt _ _ _ hz') hY hY' heq
    simp only [Lay.chain, h3, h4]
  | .small L1 x E k, h, .small L1' x' E' k', h', hv, hv', heq => by
    have hlev := same_level C hv hv' heq
    simp only [Lay.level] at hlev
    have I := small_info C hv
    have I' := small_info C hv'
    rw [show E'.level = E.level by omega] at I'
    obtain ⟨rfl, hE, h3, h4⟩ := step_eq hM I I' heq
    have := decode hM C E _ E' _ hv.2.1 hv'.2.1 hE
    simp only [Lay.chain, h3, h4, this]
  | .small L1 x E k, h, .nested L1' x' E' k' neg' lam', h', hv, hv', heq => by
    exfalso
    have hlev := same_level C hv hv' heq
    simp only [Lay.level] at hlev
    have I := small_info C hv
    have I' := nested_info C hv'
    rw [show E'.level = E.level by omega] at I'
    obtain ⟨-, -, -, h4⟩ := step_eq hM I I' heq
    obtain ⟨hU, hUB, hd, hY⟩ := Small.bounds (C.x_two _ _ _ hv.1) hv.2.2
    have hb := lam_big C hv'.2.2.2.1
    rw [h4, abs_sgn] at hY
    have hY2 : lam'.val < 2 ^ 4096 := by exact_mod_cast hY
    have : (2 : ℕ) ^ 4096 ≤ 2 ^ 4097 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact lt_irrefl _ (lt_of_lt_of_le hY2 (le_trans this hb))
  | .nested L1 x E k neg lam, h, .small L1' x' E' k', h', hv, hv', heq => by
    exfalso
    have hlev := same_level C hv hv' heq
    simp only [Lay.level] at hlev
    have I := nested_info C hv
    have I' := small_info C hv'
    rw [show E'.level = E.level by omega] at I'
    obtain ⟨-, -, -, h4⟩ := step_eq hM I I' heq
    obtain ⟨hU, hUB, hd, hY⟩ := Small.bounds (C.x_two _ _ _ hv'.1) hv'.2.2
    have hb := lam_big C hv.2.2.2.1
    rw [← h4, abs_sgn] at hY
    have hY2 : lam.val < 2 ^ 4096 := by exact_mod_cast hY
    have : (2 : ℕ) ^ 4096 ≤ 2 ^ 4097 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact lt_irrefl _ (lt_of_lt_of_le hY2 (le_trans this hb))
  | .nested L1 x E k neg lam, h, .nested L1' x' E' k' neg' lam', h', hv, hv', heq => by
    have hlev := same_level C hv hv' heq
    simp only [Lay.level] at hlev
    have I := nested_info C hv
    have I' := nested_info C hv'
    rw [show E'.level = E.level by omega] at I'
    obtain ⟨rfl, hE, h3, h4⟩ := step_eq hM I I' heq
    have hb := lam_big C hv.2.2.2.1
    have hb' := lam_big C hv'.2.2.2.1
    obtain ⟨rfl, hl⟩ := sgn_inj (le_trans Nat.one_le_two_pow hb) (le_trans Nat.one_le_two_pow hb') h4
    have e1 := decode hM C E _ E' _ hv.2.1 hv'.2.1 hE
    have e2 := decode hM C lam _ lam' _ hv.2.2.2.1 hv'.2.2.2.1 hl
    simp only [Lay.chain, h3, e1, e2]
  | .tower .., h, .small .., h', hv, hv', heq
  | .tower .., h, .nested .., h', hv, hv', heq
  | .slotted .., h, .small .., h', hv, hv', heq
  | .slotted .., h, .nested .., h', hv, hv', heq => by
    exfalso
    have hlev := same_level C hv hv' heq
    have := (val_bounds C _ _ hv'.2.1).1
    simp only [Lay.level] at hlev
    omega
  | .small .., h, .tower .., h', hv, hv', heq
  | .small .., h, .slotted .., h', hv, hv', heq
  | .nested .., h, .tower .., h', hv, hv', heq
  | .nested .., h, .slotted .., h', hv, hv', heq => by
    exfalso
    have hlev := same_level C hv hv' heq
    have := (val_bounds C _ _ hv.2.1).1
    simp only [Lay.level] at hlev
    omega

end Ctx
end OrderlyFriedman
