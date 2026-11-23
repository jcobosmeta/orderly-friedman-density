/-
# The slot encoding: nested layouts and their values

The encoding behind bases 6 and 7 (paper, Sections 5.2 to 5.5). A *layout* of a run of the
pattern `p`, from phase `h`, is either

* **level 1**: `x^z`: a piece making `x`, then a piece making `z`; or
* **a step**: `x^E · U + Y`: a piece making `x`, then a smaller layout with value `E`, then
  optionally a piece making `u` (`U = u`, with `u < x`; absent, `U = 1`), then optionally a piece
  making `y` (`Y = y ≠ 0`; absent, `Y = 0`).

The digits are in the order `x`, `E`'s digits, `u`, `y`. Two changes from the paper, both to keep
the certificate checkable by the kernel:

* `y` is always a single piece value (no nested `y`): bases 6 and 7 pass without it.
* pairs need `u < x` instead of `x ∤ u` (`u < x` implies it, and it can be counted by sorting).

Values of different layouts differ (`vals_unique`, `card` bounds below): a step value is
`x^E U + Y` with `E` huge, which the decoding lemma (`Decoding.lean`) reads back; and every
level-1 value is below `2^(B · 2^B)`, below every step value (the one "level bound" needed).

The decoding lemma needs a lower bound for linear forms in logarithms; it comes in through
`SlotDecoder`, a bundle of that bound and the threshold, so this file doesn't depend on which
bound is used (Matveev's, `Matveev.lean`, or another).
-/
import PtpLean.Decoding

namespace PtpLean

/-- A certificate for the slot encoding: for each phase `h` and length `L`, the values of the
piece of phase `h` and length `L` used as `x`, `u`, `y` and `z`, with what the encoding needs of
them. All values are below `2^B`; level-1 exponents are at least `zmin`. -/
structure SlotCert (b : ℕ) (p : List ℕ) where
  B : ℕ
  M : ℕ
  zmin : ℕ
  X : ℕ → ℕ → Finset ℕ
  U : ℕ → ℕ → Finset ℕ
  Y : ℕ → ℕ → Finset ℤ
  Z : ℕ → ℕ → Finset ℕ
  x_makes : ∀ h L, ∀ x ∈ X h L, Makes b (piece p h L) x
  x_two : ∀ h L, ∀ x ∈ X h L, 2 ≤ x
  x_lt : ∀ h L, ∀ x ∈ X h L, x < 2 ^ B
  x_notpow : ∀ h L, ∀ x ∈ X h L, ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x
  x_disj : ∀ h L L', ∀ x ∈ X h L, x ∈ X h L' → L = L'
  u_makes : ∀ h L, ∀ u ∈ U h L, Makes b (piece p h L) u
  u_two : ∀ h L, ∀ u ∈ U h L, 2 ≤ u
  u_disj : ∀ h L L', ∀ u ∈ U h L, u ∈ U h L' → L = L'
  y_makes : ∀ h L, ∀ y ∈ Y h L, Makes b (piece p h L) y
  y_ne : ∀ h L, ∀ y ∈ Y h L, y ≠ 0
  y_lt : ∀ h L, ∀ y ∈ Y h L, |y| < 2 ^ B
  y_disj : ∀ h L L', ∀ y ∈ Y h L, y ∈ Y h L' → L = L'
  z_makes : ∀ h L, ∀ z ∈ Z h L, Makes b (piece p h L) z
  z_ge : ∀ h L, ∀ z ∈ Z h L, zmin ≤ z
  z_lt : ∀ h L, ∀ z ∈ Z h L, z < 2 ^ B
  z_disj : ∀ h L L', ∀ z ∈ Z h L, z ∈ Z h L' → L = L'

/-- What the decoding lemma needs, bundled: a lower bound `f` for linear forms in logarithms of
values below `2^B`, a threshold `E₀` past which it wins, and `2^zmin` past the threshold, past
`B²`, and far enough above the level-1 values (`B 2^B < 2^zmin`). -/
structure SlotDecoder (B zmin : ℕ) where
  f : ℕ → ℝ
  hf : LinFormBound B f
  hfa : Antitone f
  E₀ : ℕ
  hE₀B : B + 1 ≤ E₀
  hE₀ : ∀ E, E₀ ≤ E → (2 : ℝ) ^ (B + 2) / 2 ^ E < f (B * (E + 1) + 1)
  hz : E₀ ≤ 2 ^ zmin
  hzB : B ^ 2 ≤ 2 ^ zmin
  hsep : B * 2 ^ B + B + 1 ≤ 2 ^ zmin

namespace SlotCert

variable {b : ℕ} {p : List ℕ} (C : SlotCert b p)

/-- The step value `x^E · U + Y` (positive in every use, so taken as a natural number). -/
def stepVal (x E U : ℕ) (Y : ℤ) : ℕ := (((x ^ E * U : ℕ) : ℤ) + Y).toNat

/-- The choices for the `u` slot: absent (`U = 1`) or a value of the piece of length `Lu`. -/
def uOpts (g Lu : ℕ) : Finset ℕ := if Lu = 0 then {1} else C.U g Lu

/-- The choices for the `y` slot: absent (`Y = 0`) or a value of the piece of length `Ly`. -/
def yOpts (g Ly : ℕ) : Finset ℤ := if Ly = 0 then {0} else C.Y g Ly

/-- The level-1 values of the `n` digits from phase `h`: `x^z`. -/
def baseVals (h n : ℕ) : Finset ℕ :=
  (Finset.range n).biUnion fun i =>
    (C.X h (i + 1)).biUnion fun x =>
      (C.Z ((h + (i + 1)) % p.length) (n - (i + 1))).image fun z => x ^ z

/-- The values of all layouts of the `n` digits from phase `h`, of every level. -/
def vals (h n : ℕ) : Finset ℕ :=
  C.baseVals h n ∪
  (Finset.range n).biUnion fun i =>
  (Finset.range n).biUnion fun Lu =>
  (Finset.range n).biUnion fun Ly =>
    if _hlt : i + 1 + Lu + Ly < n then
      (C.X h (i + 1)).biUnion fun x =>
      (vals ((h + (i + 1)) % p.length) (n - (i + 1 + Lu + Ly))).biUnion fun E =>
      ((C.uOpts ((h + (n - (Lu + Ly))) % p.length) Lu).filter (· < x)).biUnion fun U =>
      (C.yOpts ((h + (n - Ly)) % p.length) Ly).image fun Y => stepVal x E U Y
    else ∅
termination_by n
decreasing_by omega

theorem mem_baseVals {h n v : ℕ} :
    v ∈ C.baseVals h n ↔ ∃ i < n, ∃ x ∈ C.X h (i + 1),
      ∃ z ∈ C.Z ((h + (i + 1)) % p.length) (n - (i + 1)), x ^ z = v := by
  simp [baseVals]

theorem mem_vals {h n v : ℕ} :
    v ∈ C.vals h n ↔ v ∈ C.baseVals h n ∨
      ∃ i Lu Ly, i + 1 + Lu + Ly < n ∧ ∃ x ∈ C.X h (i + 1),
        ∃ E ∈ C.vals ((h + (i + 1)) % p.length) (n - (i + 1 + Lu + Ly)),
        ∃ U ∈ C.uOpts ((h + (n - (Lu + Ly))) % p.length) Lu, U < x ∧
        ∃ Y ∈ C.yOpts ((h + (n - Ly)) % p.length) Ly, stepVal x E U Y = v := by
  rw [vals]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  apply or_congr_right
  constructor
  · rintro ⟨i, hi, Lu, hLu, Ly, hLy, hmem⟩
    split_ifs at hmem with hlt
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hmem
      obtain ⟨x, hx, E, hE, U, ⟨hU, hUx⟩, Y, hY, rfl⟩ := hmem
      exact ⟨i, Lu, Ly, hlt, x, hx, E, hE, U, hU, hUx, Y, hY, rfl⟩
    · simp at hmem
  · rintro ⟨i, Lu, Ly, hlt, x, hx, E, hE, U, hU, hUx, Y, hY, rfl⟩
    refine ⟨i, by omega, Lu, by omega, Ly, by omega, ?_⟩
    split_ifs
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    exact ⟨x, hx, E, hE, U, ⟨hU, hUx⟩, Y, hY, rfl⟩

/-! ### What the values are -/

variable {C}

theorem piece_zero_len (p : List ℕ) (g : ℕ) : piece p g 0 = [] := by simp [piece]

/-- The `u` slot multiplies (absent: by 1, no digits). -/
theorem makes_mul_opt {s : List ℕ} {a : ℚ} (hs : Makes b s a) {g Lu U : ℕ}
    (hU : U ∈ C.uOpts g Lu) : Makes b (s ++ piece p g Lu) (a * U) := by
  unfold uOpts at hU
  split_ifs at hU with h0
  · rw [Finset.mem_singleton] at hU
    subst hU; subst h0
    simpa [piece_zero_len] using hs
  · exact hs.mul (C.u_makes g Lu U hU)

/-- The `y` slot adds (absent: 0, no digits). -/
theorem makes_add_opt {s : List ℕ} {a : ℚ} (hs : Makes b s a) {g Ly : ℕ} {Y : ℤ}
    (hY : Y ∈ C.yOpts g Ly) : Makes b (s ++ piece p g Ly) (a + Y) := by
  unfold yOpts at hY
  split_ifs at hY with h0
  · rw [Finset.mem_singleton] at hY
    subst hY; subst h0
    simpa [piece_zero_len] using hs
  · exact hs.add (C.y_makes g Ly Y hY)

theorem one_le_of_mem_uOpts {g Lu U : ℕ} (hU : U ∈ C.uOpts g Lu) : 1 ≤ U := by
  unfold uOpts at hU
  split_ifs at hU
  · simp at hU; omega
  · have := C.u_two g Lu U hU; omega

theorem abs_lt_of_mem_yOpts {g Ly : ℕ} {Y : ℤ} (hY : Y ∈ C.yOpts g Ly) : |Y| < 2 ^ C.B := by
  unfold yOpts at hY
  split_ifs at hY
  · simp at hY; subst hY; simp
  · exact C.y_lt g Ly Y hY

/-- `T + 2^B ≤ 2^T` once `T ≥ B + 1`. -/
theorem add_two_pow_le_two_pow {T B : ℕ} (hT : B + 1 ≤ T) : T + 2 ^ B ≤ 2 ^ T := by
  have h1 : T ≤ 2 ^ (T - 1) := by
    have := Nat.lt_two_pow_self (n := T - 1)
    omega
  have h2 : 2 ^ B ≤ 2 ^ (T - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ T = 2 ^ (T - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  omega

/-- A step value, in `ℤ`: `x^E U + Y`, and at least `2^E - 2^B`. -/
theorem stepVal_spec {x E U : ℕ} {Y : ℤ} (hx : 2 ≤ x) (hU : 1 ≤ U) (hY : |Y| < 2 ^ C.B) :
    ((stepVal x E U Y : ℕ) : ℤ) = ((x ^ E * U : ℕ) : ℤ) + Y ∨ E < C.B + 1 := by
  by_cases hE : C.B + 1 ≤ E
  · left
    apply Int.toNat_of_nonneg
    have h1 : 2 ^ E ≤ x ^ E * U :=
      le_trans (Nat.pow_le_pow_left hx E) (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 2 ^ C.B ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : ((2 ^ C.B : ℕ) : ℤ) ≤ ((x ^ E * U : ℕ) : ℤ) := by exact_mod_cast h2.trans h1
    have h4 := (abs_lt.mp hY).1
    push_cast at h3 ⊢
    linarith
  · right; omega

/-- **What the values are**: each value of `vals h n` is made by the `n` digits from phase `h`,
and is at least `2^zmin`. -/
theorem vals_spec (hT : C.B + 1 ≤ 2 ^ C.zmin) (n : ℕ) :
    ∀ h, ∀ v ∈ C.vals h n, Makes b (piece p h n) v ∧ 2 ^ C.zmin ≤ v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h v hv
  rcases C.mem_vals.mp hv with hb | ⟨i, Lu, Ly, hlt, x, hx, E, hE, U, hU, hUx, Y, hY, rfl⟩
  · obtain ⟨i, hi, x, hx, z, hz, rfl⟩ := C.mem_baseVals.mp hb
    have hx2 := C.x_two h (i + 1) x hx
    constructor
    · have := (C.x_makes h (i + 1) x hx).pow (C.z_makes _ _ z hz) (Or.inl (by positivity))
      rw [← piece_add] at this
      rw [show i + 1 + (n - (i + 1)) = n by omega] at this
      exact_mod_cast this
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) (C.z_ge _ _ z hz))
        (Nat.pow_le_pow_left hx2 z)
  · set m := n - (i + 1 + Lu + Ly) with hm
    obtain ⟨hEm, hEz⟩ := ih m (by omega) _ E hE
    have hx2 := C.x_two h (i + 1) x hx
    have hU1 := C.one_le_of_mem_uOpts hU
    have hYB := C.abs_lt_of_mem_yOpts hY
    have hEB : C.B + 1 ≤ E := le_trans hT hEz
    have hval : ((stepVal x E U Y : ℕ) : ℤ) = ((x ^ E * U : ℕ) : ℤ) + Y := by
      rcases C.stepVal_spec hx2 hU1 hYB (E := E) with h0 | h0
      · exact h0
      · omega
    constructor
    · -- the digits: x, then E's, then u, then y
      have h1 := (C.x_makes h (i + 1) x hx).pow hEm (Or.inl (by positivity))
      rw [← piece_add] at h1
      have h2 := makes_mul_opt (C := C) h1 hU
      rw [show (h + (n - (Lu + Ly))) % p.length = (h + (i + 1 + m)) % p.length by
        congr 1; omega, ← piece_add] at h2
      have h3 := makes_add_opt (C := C) h2 hY
      rw [show (h + (n - Ly)) % p.length = (h + (i + 1 + m + Lu)) % p.length by
        congr 1; omega, ← piece_add, show i + 1 + m + Lu + Ly = n by omega] at h3
      have hq : ((stepVal x E U Y : ℕ) : ℚ) = (x : ℚ) ^ E * U + Y := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hval
        push_cast at this
        exact this
      rw [hq]
      exact h3
    · -- at least 2^E - 2^B ≥ 2^zmin
      have h1 : 2 ^ E ≤ x ^ E * U :=
        le_trans (Nat.pow_le_pow_left hx2 E) (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : 2 ^ C.zmin + 2 ^ C.B ≤ 2 ^ E := by
        have := add_two_pow_le_two_pow (T := E) (B := C.B) hEB
        have : 2 ^ C.zmin ≤ E := hEz
        omega
      have h3 := (abs_lt.mp hYB).1
      have h4 : ((2 ^ C.zmin : ℕ) : ℤ) + ((2 ^ C.B : ℕ) : ℤ) ≤ ((x ^ E * U : ℕ) : ℤ) := by
        exact_mod_cast h2.trans h1
      have : ((2 ^ C.zmin : ℕ) : ℤ) ≤ ((stepVal x E U Y : ℕ) : ℤ) := by
        rw [hval]; push_cast at h4 ⊢; linarith
      exact_mod_cast this

/-! ### The level cut, and reading a value back -/

/-- Level-1 values are below `2^(B · 2^B)`. -/
theorem baseVals_lt {h n v : ℕ} (hv : v ∈ C.baseVals h n) : v < 2 ^ (C.B * 2 ^ C.B) := by
  obtain ⟨i, hi, x, hx, z, hz, rfl⟩ := C.mem_baseVals.mp hv
  have hxB := C.x_lt h (i + 1) x hx
  have hx2 := C.x_two h (i + 1) x hx
  have hzB := C.z_lt _ _ z hz
  have h1 : 1 < 2 ^ C.B := by omega
  calc x ^ z ≤ (2 ^ C.B) ^ z := Nat.pow_le_pow_left hxB.le z
    _ < (2 ^ C.B) ^ (2 ^ C.B) := Nat.pow_lt_pow_right h1 hzB
    _ = 2 ^ (C.B * 2 ^ C.B) := by rw [← pow_mul]

/-- Step values are at least `2^(B · 2^B)`: above every level-1 value. -/
theorem le_stepVal (D : SlotDecoder C.B C.zmin) {h L x E U g Lu g' Ly : ℕ} {Y : ℤ}
    (hx : x ∈ C.X h L) (hE : 2 ^ C.zmin ≤ E) (hU : U ∈ C.uOpts g Lu)
    (hY : Y ∈ C.yOpts g' Ly) : 2 ^ (C.B * 2 ^ C.B) ≤ stepVal x E U Y := by
  have hx2 := C.x_two h L x hx
  have hU1 := C.one_le_of_mem_uOpts hU
  have hYB := C.abs_lt_of_mem_yOpts hY
  have hsep := D.hsep
  have hEB : C.B + 1 ≤ E := by omega
  have hval : ((stepVal x E U Y : ℕ) : ℤ) = ((x ^ E * U : ℕ) : ℤ) + Y := by
    rcases C.stepVal_spec hx2 hU1 hYB (E := E) with h0 | h0
    · exact h0
    · omega
  have h1 : 2 ^ E ≤ x ^ E * U :=
    le_trans (Nat.pow_le_pow_left hx2 E) (Nat.le_mul_of_pos_right _ (by omega))
  -- 2^E ≥ 2^(B 2^B + B + 1) ≥ 2^(B 2^B) + 2^B
  have h2 : 2 ^ (C.B * 2 ^ C.B) + 2 ^ C.B ≤ 2 ^ E := by
    have ha : 2 ^ (C.B * 2 ^ C.B + C.B + 1) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb : 2 ^ (C.B * 2 ^ C.B) + 2 ^ C.B ≤ 2 ^ (C.B * 2 ^ C.B + C.B + 1) := by
      rw [pow_succ, pow_add]
      have e1 : 2 ^ (C.B * 2 ^ C.B) ≤ 2 ^ (C.B * 2 ^ C.B) * 2 ^ C.B :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have e2 : 2 ^ C.B ≤ 2 ^ (C.B * 2 ^ C.B) * 2 ^ C.B :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega
    omega
  have h3 := (abs_lt.mp hYB).1
  have h4 : ((2 ^ (C.B * 2 ^ C.B) : ℕ) : ℤ) + ((2 ^ C.B : ℕ) : ℤ) ≤ ((x ^ E * U : ℕ) : ℤ) := by
    exact_mod_cast h2.trans h1
  have : ((2 ^ (C.B * 2 ^ C.B) : ℕ) : ℤ) ≤ ((stepVal x E U Y : ℕ) : ℤ) := by
    rw [hval]; push_cast at h4 ⊢; linarith
  exact_mod_cast this

/-- **Reading a step value back**: equal step values have equal `x`, `E`, `U` and `Y` (the
decoding lemma, with `u < x` for `x ∤ u`). -/
theorem step_inj (D : SlotDecoder C.B C.zmin) {h L h' L' x x' E E' U U' g Lu g₁ Lu' g' Ly g₁' Ly' : ℕ}
    {Y Y' : ℤ} (hx : x ∈ C.X h L) (hx' : x' ∈ C.X h' L') (hE : 2 ^ C.zmin ≤ E)
    (hE' : 2 ^ C.zmin ≤ E') (hU : U ∈ C.uOpts g Lu) (hUx : U < x) (hU' : U' ∈ C.uOpts g₁ Lu')
    (hUx' : U' < x') (hY : Y ∈ C.yOpts g' Ly) (hY' : Y' ∈ C.yOpts g₁' Ly')
    (heq : stepVal x E U Y = stepVal x' E' U' Y') : x = x' ∧ E = E' ∧ U = U' ∧ Y = Y' := by
  have hx2 := C.x_two h L x hx
  have hx2' := C.x_two h' L' x' hx'
  have hU1 := C.one_le_of_mem_uOpts hU
  have hU1' := C.one_le_of_mem_uOpts hU'
  have hYB := C.abs_lt_of_mem_yOpts hY
  have hYB' := C.abs_lt_of_mem_yOpts hY'
  have hsep := D.hsep
  have hval : ((stepVal x E U Y : ℕ) : ℤ) = ((x ^ E * U : ℕ) : ℤ) + Y := by
    rcases C.stepVal_spec hx2 hU1 hYB (E := E) with h0 | h0
    · exact h0
    · omega
  have hval' : ((stepVal x' E' U' Y' : ℕ) : ℤ) = ((x' ^ E' * U' : ℕ) : ℤ) + Y' := by
    rcases C.stepVal_spec hx2' hU1' hYB' (E := E') with h0 | h0
    · exact h0
    · omega
  have hz : ((x ^ E * U : ℕ) : ℤ) + Y = ((x' ^ E' * U' : ℕ) : ℤ) + Y' := by
    rw [← hval, ← hval', heq]
  exact decode D.hf D.hfa D.hE₀B D.hE₀ hx2 hx2' (C.x_lt h L x hx) (C.x_lt h' L' x' hx')
    (C.x_notpow h L x hx) (C.x_notpow h' L' x' hx') hU1 hU1'
    (lt_trans hUx (C.x_lt h L x hx)) (lt_trans hUx' (C.x_lt h' L' x' hx'))
    (Nat.not_dvd_of_pos_of_lt (by omega) hUx) (Nat.not_dvd_of_pos_of_lt (by omega) hUx')
    hYB hYB' (le_trans D.hz hE) (le_trans D.hz hE') (le_trans D.hzB hE) (le_trans D.hzB hE') hz

theorem uOpts_inj {g Lu Lu' U : ℕ} (h1 : U ∈ C.uOpts g Lu) (h2 : U ∈ C.uOpts g Lu') : Lu = Lu' := by
  unfold uOpts at h1 h2
  split_ifs at h1 h2 with ha hb hb
  · omega
  · simp at h1; subst h1; have := C.u_two g Lu' 1 h2; omega
  · simp at h2; subst h2; have := C.u_two g Lu 1 h1; omega
  · exact C.u_disj g Lu Lu' U h1 h2

theorem yOpts_inj {g Ly Ly' : ℕ} {Y : ℤ} (h1 : Y ∈ C.yOpts g Ly) (h2 : Y ∈ C.yOpts g Ly') :
    Ly = Ly' := by
  unfold yOpts at h1 h2
  split_ifs at h1 h2 with ha hb hb
  · omega
  · simp at h1; subst h1; exact absurd rfl (C.y_ne g Ly' 0 h2)
  · simp at h2; subst h2; exact absurd rfl (C.y_ne g Ly 0 h1)
  · exact C.y_disj g Ly Ly' Y h1 h2

theorem two_le_B {h L x : ℕ} (hx : x ∈ C.X h L) : 2 ≤ C.B := by
  by_contra hlt
  have h1 : 2 ^ C.B ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := C.x_lt h L x hx
  have := C.x_two h L x hx
  omega

theorem one_le_zmin (D : SlotDecoder C.B C.zmin) {h L x : ℕ} (hx : x ∈ C.X h L) :
    1 ≤ C.zmin := by
  have hB := C.two_le_B hx
  have hsep := D.hsep
  by_contra h0
  have hz : C.zmin = 0 := by omega
  rw [hz, pow_zero] at hsep
  omega

/-- **A value tells the length of its layout**: if `v` is a value of `n` digits and of `n'`
digits from the same phase, then `n = n'`. -/
theorem vals_unique (D : SlotDecoder C.B C.zmin) (n : ℕ) :
    ∀ h n' v, v ∈ C.vals h n → v ∈ C.vals h n' → n = n' := by
  have hT : C.B + 1 ≤ 2 ^ C.zmin := by have := D.hsep; nlinarith [Nat.one_le_two_pow (n := C.B)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h n' v hv hv'
  rcases C.mem_vals.mp hv with hb | ⟨i, Lu, Ly, hlt, x, hx, E, hE, U, hU, hUx, Y, hY, rfl⟩ <;>
    rcases C.mem_vals.mp hv' with hb' | ⟨i', Lu', Ly', hlt', x', hx', E', hE', U', hU', hUx', Y',
      hY', heq⟩
  · -- two level-1 values: x^z = x'^z'
    obtain ⟨i, hi, x, hx, z, hz, rfl⟩ := C.mem_baseVals.mp hb
    obtain ⟨i', hi', x', hx', z', hz', heq⟩ := C.mem_baseVals.mp hb'
    have hz1 : 1 ≤ z := le_trans (C.one_le_zmin D hx) (C.z_ge _ _ z hz)
    have hz1' : 1 ≤ z' := le_trans (C.one_le_zmin D hx') (C.z_ge _ _ z' hz')
    obtain ⟨rfl, rfl⟩ := pow_inj_of_not_pow (C.x_notpow _ _ x hx) (C.x_notpow _ _ x' hx')
      hz1 hz1' heq.symm
    have hii : i + 1 = i' + 1 := C.x_disj h _ _ x hx hx'
    obtain rfl : i = i' := by omega
    have := C.z_disj _ _ _ z hz hz'
    omega
  · exact absurd (heq ▸ C.baseVals_lt hb) (not_lt.mpr (C.le_stepVal D hx'
      ((C.vals_spec hT _ _ E' hE').2) hU' hY'))
  · exact absurd (C.baseVals_lt hb') (not_lt.mpr (C.le_stepVal D hx
      ((C.vals_spec hT _ _ E hE).2) hU hY))
  · -- two steps: read back x, E, U, Y, then the lengths
    obtain ⟨rfl, rfl, rfl, rfl⟩ := C.step_inj D hx' hx ((C.vals_spec hT _ _ E' hE').2)
      ((C.vals_spec hT _ _ E hE).2) hU' hUx' hU hUx hY' hY heq
    have hii : i' + 1 = i + 1 := C.x_disj h _ _ x' hx' hx
    obtain rfl : i' = i := by omega
    have hm := ih _ (by omega) _ _ E' hE hE'
    have hLu : Lu = Lu' := by
      rw [show (h + (n - (Lu + Ly))) % p.length = (h + (n' - (Lu' + Ly'))) % p.length by
        congr 1; omega] at hU
      exact C.uOpts_inj hU hU'
    subst hLu
    have hLy : Ly = Ly' := by
      rw [show (h + (n - Ly)) % p.length = (h + (n' - Ly')) % p.length by
        congr 1; omega] at hY
      exact C.yOpts_inj hY hY'
    omega

end SlotCert

end PtpLean
