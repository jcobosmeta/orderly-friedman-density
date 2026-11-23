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

/-! ### Counting layouts -/

/-- The pairs `(x, U)` of an `x` piece of phase `h` and length `L1` and a `u` slot of length `Lu`
at phase `g` (`Lu = 0`: no `u`, `U = 1`), with `U < x`. -/
def pairs (h L1 g Lu : ℕ) : Finset (ℕ × ℕ) :=
  (C.X h L1 ×ˢ C.uOpts g Lu).filter fun q => q.2 < q.1

/-- The slot lengths `(i, Lu, Ly)` (the `x` piece has length `i + 1`) that leave room for `E`. -/
def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
    fun t => t.1 + 1 + t.2.1 + t.2.2 < n

end SlotCert

/-- Plain numbers behind the count of layouts: `base h L1 L` for the level-1 pairs `(x, z)`,
`w h L1 g Lu` for the pairs `(x, U)`, `yc g Ly` for the `y` slot. -/
structure SlotCounts where
  base : ℕ → ℕ → ℕ → ℕ
  w : ℕ → ℕ → ℕ → ℕ → ℕ
  yc : ℕ → ℕ → ℕ

/-- The number of layouts of `n` digits from phase `h`, of every level, counted from `K`. -/
def slotCount (P : ℕ) (K : SlotCounts) (h n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, K.base h (i + 1) (n - (i + 1))) +
  ∑ t ∈ Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n),
    if _hlt : t.1 + 1 + t.2.1 + t.2.2 < n then
      K.w h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % P) t.2.1 *
        K.yc ((h + (n - t.2.2)) % P) t.2.2 *
        slotCount P K ((h + (t.1 + 1)) % P) (n - (t.1 + 1 + t.2.1 + t.2.2))
    else 0
termination_by n
decreasing_by omega

namespace SlotCert

variable {b : ℕ} {p : List ℕ} {C : SlotCert b p}

/-- **The count is a lower bound for the number of distinct values**: different layouts have
different values. -/
theorem count_le_card (D : SlotDecoder C.B C.zmin) (K : SlotCounts)
    (hbase : ∀ h L1 L, K.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % p.length) L).card)
    (hw : ∀ h L1 g Lu, K.w h L1 g Lu ≤ (C.pairs h L1 g Lu).card)
    (hy : ∀ g Ly, K.yc g Ly ≤ (C.yOpts g Ly).card) (n : ℕ) :
    ∀ h, slotCount p.length K h n ≤ (C.vals h n).card := by
  have hT : C.B + 1 ≤ 2 ^ C.zmin := by have := D.hsep; nlinarith [Nat.one_le_two_pow (n := C.B)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h
  -- the level-1 layouts (i, x, z) and the steps ((i, Lu, Ly), (x, U), (E, Y))
  set Sb := (Finset.range n).sigma fun i =>
    C.X h (i + 1) ×ˢ C.Z ((h + (i + 1)) % p.length) (n - (i + 1)) with hSbdef
  set S := (triples n).sigma fun t =>
    C.pairs h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % p.length) t.2.1 ×ˢ
      (C.vals ((h + (t.1 + 1)) % p.length) (n - (t.1 + 1 + t.2.1 + t.2.2)) ×ˢ
        C.yOpts ((h + (n - t.2.2)) % p.length) t.2.2) with hSdef
  have hSb : Sb.card = ∑ i ∈ Finset.range n,
      (C.X h (i + 1)).card * (C.Z ((h + (i + 1)) % p.length) (n - (i + 1))).card := by
    simp [hSbdef, Finset.card_sigma, Finset.card_product]
  have hS : S.card = ∑ t ∈ triples n,
      (C.pairs h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % p.length) t.2.1).card *
      ((C.vals ((h + (t.1 + 1)) % p.length) (n - (t.1 + 1 + t.2.1 + t.2.2))).card *
        (C.yOpts ((h + (n - t.2.2)) % p.length) t.2.2).card) := by
    simp [hSdef, Finset.card_sigma, Finset.card_product]
  -- the value map is one-to-one on all of them
  have hinj : (Sb.disjSum S).card ≤ (C.vals h n).card := by
    apply Finset.card_le_card_of_injOn
      (Sum.elim (fun q => q.2.1 ^ q.2.2) (fun q => stepVal q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2))
    · rintro (⟨i, x, z⟩ | ⟨⟨i, Lu, Ly⟩, ⟨x, U⟩, E, Y⟩) hq
      · simp only [Finset.mem_coe, Finset.inl_mem_disjSum,
                    hSbdef, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hq
        simp only [Sum.elim_inl, Finset.mem_coe]
        exact C.mem_vals.mpr (Or.inl (C.mem_baseVals.mpr ⟨i, hq.1, x, hq.2.1, z, hq.2.2, rfl⟩))
      · simp only [Finset.mem_coe, Finset.inr_mem_disjSum,
                    hSdef, Finset.mem_sigma, triples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, pairs] at hq
        simp only [Sum.elim_inr, Finset.mem_coe]
        obtain ⟨⟨-, hlt⟩, ⟨⟨hx, hU⟩, hUx⟩, hE, hY⟩ := hq
        exact C.mem_vals.mpr (Or.inr ⟨i, Lu, Ly, hlt, x, hx, E, hE, U, hU, hUx, Y, hY, rfl⟩)
    · rintro (⟨i, x, z⟩ | ⟨⟨i, Lu, Ly⟩, ⟨x, U⟩, E, Y⟩) hq
        (⟨i', x', z'⟩ | ⟨⟨i', Lu', Ly'⟩, ⟨x', U'⟩, E', Y'⟩) hq' heq
      · -- two level-1 layouts
        simp only [Finset.mem_coe, Finset.inl_mem_disjSum,
                    hSbdef, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hq hq'
        simp only [Sum.elim_inl] at heq
        have hz1 : 1 ≤ z := le_trans (C.one_le_zmin D hq.2.1) (C.z_ge _ _ z hq.2.2)
        have hz1' : 1 ≤ z' := le_trans (C.one_le_zmin D hq'.2.1) (C.z_ge _ _ z' hq'.2.2)
        obtain ⟨rfl, rfl⟩ := pow_inj_of_not_pow (C.x_notpow _ _ x hq.2.1)
          (C.x_notpow _ _ x' hq'.2.1) hz1 hz1' heq
        have hii : i + 1 = i' + 1 := C.x_disj h _ _ x hq.2.1 hq'.2.1
        obtain rfl : i = i' := by omega
        rfl
      · -- a level-1 layout and a step: the level cut
        exfalso
        simp only [Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
          hSbdef, hSdef, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_product, triples, Finset.mem_filter, pairs] at hq hq'
        simp only [Sum.elim_inl, Sum.elim_inr] at heq
        have hlt := C.baseVals_lt (C.mem_baseVals.mpr ⟨i, hq.1, x, hq.2.1, z, hq.2.2, rfl⟩)
        have hge := C.le_stepVal D hq'.2.1.1.1 ((C.vals_spec hT _ _ E' hq'.2.2.1).2)
          hq'.2.1.1.2 hq'.2.2.2
        omega
      · exfalso
        simp only [Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
          hSbdef, hSdef, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_product, triples, Finset.mem_filter, pairs] at hq hq'
        simp only [Sum.elim_inl, Sum.elim_inr] at heq
        have hlt := C.baseVals_lt (C.mem_baseVals.mpr ⟨i', hq'.1, x', hq'.2.1, z', hq'.2.2, rfl⟩)
        have hge := C.le_stepVal D hq.2.1.1.1 ((C.vals_spec hT _ _ E hq.2.2.1).2)
          hq.2.1.1.2 hq.2.2.2
        omega
      · -- two steps: read back x, E, U, Y, then the lengths
        simp only [Finset.mem_coe, Finset.inr_mem_disjSum,
                    hSdef, Finset.mem_sigma, triples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, pairs] at hq hq'
        simp only [Sum.elim_inr] at heq
        obtain ⟨⟨-, hlt⟩, ⟨⟨hx, hU⟩, hUx⟩, hE, hY⟩ := hq
        obtain ⟨⟨-, hlt'⟩, ⟨⟨hx', hU'⟩, hUx'⟩, hE', hY'⟩ := hq'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := C.step_inj D hx hx' ((C.vals_spec hT _ _ E hE).2)
          ((C.vals_spec hT _ _ E' hE').2) hU hUx hU' hUx' hY hY' heq
        have hii : i + 1 = i' + 1 := C.x_disj h _ _ x hx hx'
        obtain rfl : i = i' := by omega
        have hm := C.vals_unique D _ _ _ E hE hE'
        have hLu : Lu = Lu' := by
          rw [show (h + (n - (Lu + Ly))) % p.length = (h + (n - (Lu' + Ly'))) % p.length by
            congr 1; omega] at hU
          exact C.uOpts_inj hU hU'
        subst hLu
        have hLy : Ly = Ly' := by omega
        subst hLy
        rfl
  -- the count is at most |Sb| + |S|
  have hcount : slotCount p.length K h n ≤ Sb.card + S.card := by
    rw [slotCount]
    apply add_le_add
    · rw [hSb]
      exact Finset.sum_le_sum fun i _ => hbase _ _ _
    · rw [hS, triples, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro t _
      simp only [dite_eq_ite]
      split_ifs with hlt
      · rw [mul_assoc]
        apply Nat.mul_le_mul (hw _ _ _ _)
        rw [mul_comm (K.yc _ _)]
        exact Nat.mul_le_mul (ih _ (by omega) _) (hy _ _)
      · exact le_rfl
  rw [Finset.card_disjSum] at hinj
  exact hcount.trans hinj

/-! ### A count the kernel can compute -/

/-- Rows `n, n - 1, …, 0` of a count of layouts with slots of length at most `M` (the `x` piece
`1..M`), by dynamic programming with structural recursion (so the kernel can evaluate it). -/
def slotTable (P M : ℕ) (K : SlotCounts) : ℕ → List (List ℕ)
  | 0 => [List.replicate P 0]
  | n + 1 =>
    let T := slotTable P M K n
    ((List.range P).map fun h =>
      ((List.range M).map fun i =>
        if i + 1 ≤ n + 1 then K.base h (i + 1) (n + 1 - (i + 1)) else 0).sum +
      ((List.range M).map fun i => ((List.range (M + 1)).map fun Lu =>
        ((List.range (M + 1)).map fun Ly =>
          if i + 1 + Lu + Ly < n + 1 then
            K.w h (i + 1) ((h + (n + 1 - (Lu + Ly))) % P) Lu *
              K.yc ((h + (n + 1 - Ly)) % P) Ly *
              (T.getD (n - (n + 1 - (i + 1 + Lu + Ly))) []).getD ((h + (i + 1)) % P) 0
          else 0).sum).sum).sum) :: T

/-- The computable count of layouts of `n` digits from phase `h`. -/
def dpCount (P M : ℕ) (K : SlotCounts) (h n : ℕ) : ℕ := ((slotTable P M K n).headD []).getD h 0

theorem slotTable_getD (P M : ℕ) (K : SlotCounts) :
    ∀ n i, i ≤ n → (slotTable P M K n).getD i [] = (slotTable P M K (n - i)).headD []
  | 0, 0, _ => by simp [slotTable]
  | n + 1, 0, _ => by simp [slotTable]
  | n + 1, i + 1, h => by
    rw [Nat.add_sub_add_right, ← slotTable_getD P M K n i (by omega), slotTable.eq_2]
    simp

theorem sum_range_list (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := list_sum_range f m

/-- The recursion behind `dpCount`. -/
theorem dpCount_succ {P : ℕ} (M : ℕ) (K : SlotCounts) {h : ℕ} (hh : h < P) (n : ℕ) :
    dpCount P M K h (n + 1) =
      (∑ i ∈ Finset.range M, if i + 1 ≤ n + 1 then K.base h (i + 1) (n + 1 - (i + 1)) else 0) +
      ∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1), ∑ Ly ∈ Finset.range (M + 1),
        if i + 1 + Lu + Ly < n + 1 then
          K.w h (i + 1) ((h + (n + 1 - (Lu + Ly))) % P) Lu *
            K.yc ((h + (n + 1 - Ly)) % P) Ly *
            dpCount P M K ((h + (i + 1)) % P) (n + 1 - (i + 1 + Lu + Ly))
        else 0 := by
  rw [dpCount, slotTable.eq_2]
  simp only [List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hh, Option.map_some, Option.getD_some]
  rw [sum_range_list, sum_range_list]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [sum_range_list]
  apply Finset.sum_congr rfl; intro Lu _
  rw [sum_range_list]
  apply Finset.sum_congr rfl; intro Ly _
  split_ifs with hlt
  · rw [dpCount, ← List.getD_eq_getElem?_getD (l := slotTable P M K n),
      slotTable_getD P M K n _ (by omega),
      show n - (n - (n + 1 - (i + 1 + Lu + Ly))) = n + 1 - (i + 1 + Lu + Ly) by omega]
    simp only [List.getD_eq_getElem?_getD]
  · rfl

theorem dpCount_zero (P M : ℕ) (K : SlotCounts) (h : ℕ) : dpCount P M K h 0 = 0 := by
  simp [dpCount, slotTable, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- A sum over `range M` is at most one over `range N` when the terms past `N` vanish and the rest
are smaller. -/
theorem sum_range_le_sum_range {M N : ℕ} {f g : ℕ → ℕ}
    (hle : ∀ i, i < M → i < N → f i ≤ g i) (hzero : ∀ i, i < M → N ≤ i → f i = 0) :
    ∑ i ∈ Finset.range M, f i ≤ ∑ i ∈ Finset.range N, g i := by
  calc ∑ i ∈ Finset.range M, f i = ∑ i ∈ (Finset.range M).filter (· < N), f i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        split_ifs with h0
        · rfl
        · exact hzero i (Finset.mem_range.mp hi) (by omega)
    _ ≤ ∑ i ∈ (Finset.range M).filter (· < N), g i := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact hle i hi.1 hi.2
    _ ≤ ∑ i ∈ Finset.range N, g i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact hi.2
        · intros; exact Nat.zero_le _

/-- The computable count is at most the full count (it uses only slots up to `M`). -/
theorem dpCount_le_slotCount {P : ℕ} (M : ℕ) (K : SlotCounts) (n : ℕ) :
    ∀ h, h < P → dpCount P M K h n ≤ slotCount P K h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h hh
  rcases n with _ | n
  · rw [dpCount_zero]; exact Nat.zero_le _
  rw [dpCount_succ M K hh, slotCount]
  apply add_le_add
  · -- the level-1 part: a sub-sum
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intros; exact Nat.zero_le _
  · -- the steps: a sub-sum of the full one, term by term smaller
    have hP : 0 < P := by omega
    simp only [dite_eq_ite, Finset.sum_product]
    apply sum_range_le_sum_range
    · intro i hiM hin
      apply sum_range_le_sum_range
      · intro Lu hLuM hLun
        apply sum_range_le_sum_range
        · intro Ly hLyM hLyn
          split_ifs with hlt
          · exact Nat.mul_le_mul_left _ (ih _ (by omega) _ (Nat.mod_lt _ hP))
          · exact le_rfl
        · intro Ly _ hLyn
          exact ite_eq_right_iff.mpr fun hc => absurd hc (by omega)
      · intro Lu _ hLun
        apply Finset.sum_eq_zero
        intro Ly _
        exact ite_eq_right_iff.mpr fun hc => absurd hc (by omega)
    · intro i _ hin
      apply Finset.sum_eq_zero; intro Lu _
      apply Finset.sum_eq_zero; intro Ly _
      exact ite_eq_right_iff.mpr fun hc => absurd hc (by omega)

/-! ### Growth at every length -/

/-- `(a - c) mod P` for `a < P`, without underflow: `(a + P c - c) mod P`. -/
def subMod (P a c : ℕ) : ℕ := (a + P * c - c) % P

theorem subMod_eq {P a c : ℕ} (hP : 0 < P) (hc : c ≤ a) : (a - c) % P = subMod P (a % P) c := by
  unfold subMod
  have hcP : c ≤ P * c := Nat.le_mul_of_pos_left c hP
  have h1 : (a - c) + P * c = (a % P + P * c - c) + P * (a / P) := by
    have := Nat.mod_add_div a P
    omega
  rw [← Nat.add_mul_mod_self_left (a - c) P c, h1, Nat.add_mul_mod_self_left]

/-- **Growth at every length.** If a positive vector `v` (indexed by start and end phase) passes
the one-level check at `1/μ` (`hstep`: the paper's operator, applied to `v`, is at least `v`),
and the count is at least `C₀ μ^n v` on a window of `3M + 1` lengths, then it is at least
`C₀ μ^n v` at every length from the window on. -/
theorem dpCount_growth {P M : ℕ} (hP : 0 < P) (K : SlotCounts) (μ C₀ : ℚ) (v : ℕ → ℕ → ℚ)
    (n₀ : ℕ) (hμ : 0 < μ) (hC₀ : 0 ≤ C₀)
    (hstep : ∀ h < P, ∀ e < P, v h e ≤
      ∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1), ∑ Ly ∈ Finset.range (M + 1),
        (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          μ ^ (i + 1 + Lu + Ly) * v ((h + (i + 1)) % P) (subMod P e (Lu + Ly)))
    (hwin : ∀ n, n₀ ≤ n → n ≤ n₀ + 3 * M → ∀ h < P,
      C₀ * μ ^ n * v h ((h + n) % P) ≤ dpCount P M K h n) :
    ∀ n, n₀ ≤ n → ∀ h < P, C₀ * μ ^ n * v h ((h + n) % P) ≤ dpCount P M K h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h hh
  by_cases hsmall : n ≤ n₀ + 3 * M
  · exact hwin n hn hsmall h hh
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set e := (h + (n' + 1)) % P with he
  have heP : e < P := Nat.mod_lt _ hP
  rw [dpCount_succ M K hh]
  push_cast
  -- each step term is at least C₀ μ^n (its share of the check)
  have hterm : ∀ i ∈ Finset.range M, ∀ Lu ∈ Finset.range (M + 1), ∀ Ly ∈ Finset.range (M + 1),
      C₀ * μ ^ (n' + 1) * ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) *
        (K.yc (subMod P e Ly) Ly : ℚ) / μ ^ (i + 1 + Lu + Ly) *
          v ((h + (i + 1)) % P) (subMod P e (Lu + Ly))) ≤
      (if i + 1 + Lu + Ly < n' + 1 then
        (K.w h (i + 1) ((h + (n' + 1 - (Lu + Ly))) % P) Lu : ℚ) *
          (K.yc ((h + (n' + 1 - Ly)) % P) Ly : ℚ) *
          (dpCount P M K ((h + (i + 1)) % P) (n' + 1 - (i + 1 + Lu + Ly)) : ℚ)
      else 0) := by
    intro i hi Lu hLu Ly hLy
    simp only [Finset.mem_range] at hi hLu hLy
    have hc : i + 1 + Lu + Ly < n' + 1 := by omega
    simp only [hc, ↓reduceIte]
    set m := n' + 1 - (i + 1 + Lu + Ly) with hm
    have hg : (h + (n' + 1 - (Lu + Ly))) % P = subMod P e (Lu + Ly) := by
      rw [show h + (n' + 1 - (Lu + Ly)) = h + (n' + 1) - (Lu + Ly) by omega, he]
      exact subMod_eq hP (by omega)
    have hg' : (h + (n' + 1 - Ly)) % P = subMod P e Ly := by
      rw [show h + (n' + 1 - Ly) = h + (n' + 1) - Ly by omega, he]
      exact subMod_eq hP (by omega)
    rw [hg, hg']
    have hih := ih m (by omega) (by omega) ((h + (i + 1)) % P) (Nat.mod_lt _ hP)
    have hphase : ((h + (i + 1)) % P + m) % P = subMod P e (Lu + Ly) := by
      rw [Nat.mod_add_mod, ← hg]
      congr 1
      omega
    rw [hphase] at hih
    have hw0 : (0 : ℚ) ≤ (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) *
        (K.yc (subMod P e Ly) Ly : ℚ) := by positivity
    have hnk : n' + 1 = m + (i + 1 + Lu + Ly) := by omega
    have hμk : (0 : ℚ) < μ ^ (i + 1 + Lu + Ly) := pow_pos hμ _
    calc C₀ * μ ^ (n' + 1) * ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) *
          (K.yc (subMod P e Ly) Ly : ℚ) / μ ^ (i + 1 + Lu + Ly) *
            v ((h + (i + 1)) % P) (subMod P e (Lu + Ly)))
        = ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ)) *
            (C₀ * μ ^ m * v ((h + (i + 1)) % P) (subMod P e (Lu + Ly))) := by
          rw [hnk, pow_add]
          field_simp
      _ ≤ ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ)) *
            (dpCount P M K ((h + (i + 1)) % P) m : ℚ) :=
          mul_le_mul_of_nonneg_left hih hw0

  have hpos : (0 : ℚ) ≤ C₀ * μ ^ (n' + 1) := by positivity
  calc C₀ * μ ^ (n' + 1) * v h e
      ≤ C₀ * μ ^ (n' + 1) * ∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1),
          ∑ Ly ∈ Finset.range (M + 1),
          (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
            μ ^ (i + 1 + Lu + Ly) * v ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) :=
        mul_le_mul_of_nonneg_left (hstep h hh e heP) hpos
    _ ≤ ∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1), ∑ Ly ∈ Finset.range (M + 1),
          (if i + 1 + Lu + Ly < n' + 1 then
            (K.w h (i + 1) ((h + (n' + 1 - (Lu + Ly))) % P) Lu : ℚ) *
              (K.yc ((h + (n' + 1 - Ly)) % P) Ly : ℚ) *
              (dpCount P M K ((h + (i + 1)) % P) (n' + 1 - (i + 1 + Lu + Ly)) : ℚ)
          else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun Lu hLu =>
          Finset.sum_le_sum fun Ly hLy => hterm i hi Lu hLu Ly hLy
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)

end SlotCert

end PtpLean
