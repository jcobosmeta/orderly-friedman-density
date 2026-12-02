/-
# Nested slots: layouts by level, with a nested `y`

The slot encoding with the paper's nested sums (Sections 4.4 and 4.5), for bases 6 to 9 (bases 6
and 7 use no nested `y`: `SlotCert.toNest`). A layout of level 1 is `x^z`; a layout of level `ℓ + 1` is `U x^E + Y` with `E` of
level `ℓ`, a pair `(x, U)` from the certificate's pair sets (absent `u`: `U = 1`; every pair has
`x ∤ U`, however the certificate proves it), and `Y` either absent, `±` a piece value, or `±` a
value of any level up to `ℓ`. The digits are in the order `x`, `E`, `u`, `Y`.

The levels are separated by size (`level_step`, `level_sep`): level `ℓ` lies in `[lo ℓ, hi ℓ]`, with
`lo 1 = 2^zmin`, `hi 1 = 2^(B 2^Bz)`, `lo (ℓ+1) = 2^(lo ℓ - 1)`, `hi (ℓ+1) = 2^(B hi ℓ + B + 2)`,
and `hi ℓ ≤ 2^(lo ℓ / 2)` at every level (`levels_ok`).
-/
import OrderlyFriedman.Threshold
import OrderlyFriedman.Slots

namespace OrderlyFriedman

/-! ### Levels separated by size -/

/-- **One level up.** If `B ≥ 1`, `E ∈ [a, b]`, `1 ≤ U < 2^B`, `2 ≤ x < 2^B` and `|Y| ≤ b < 2^(a-1)`, then
`U x^E + Y` lies in `[2^(a-1), 2^(B b + B + 2)]`. -/
theorem level_step {B a b E U x : ℕ} {Y : ℤ} (hB : 1 ≤ B) (ha : 1 ≤ a) (hEa : a ≤ E) (hEb : E ≤ b)
    (hU : 1 ≤ U) (hUB : U < 2 ^ B) (hx : 2 ≤ x) (hxB : x < 2 ^ B) (hY : |Y| ≤ b)
    (hb : b < 2 ^ (a - 1)) :
    (2 : ℤ) ^ (a - 1) ≤ ((U * x ^ E : ℕ) : ℤ) + Y ∧
      ((U * x ^ E : ℕ) : ℤ) + Y ≤ 2 ^ (B * b + B + 2) := by
  have hxE : 2 ^ E ≤ x ^ E := Nat.pow_le_pow_left hx E
  have h2a : 2 ^ a ≤ U * x ^ E :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hEa) (le_trans hxE (Nat.le_mul_of_pos_left _ hU))
  have hsplit : (2 : ℕ) ^ a = 2 ^ (a - 1) + 2 ^ (a - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have hYabs := abs_le.mp hY
  constructor
  · have : ((2 ^ a : ℕ) : ℤ) ≤ ((U * x ^ E : ℕ) : ℤ) := by exact_mod_cast h2a
    have hb' : (b : ℤ) < 2 ^ (a - 1) := by exact_mod_cast hb
    rw [hsplit] at this; push_cast at this ⊢
    linarith
  · have hxE' : x ^ E ≤ (2 ^ B) ^ b :=
      le_trans (Nat.pow_le_pow_left hxB.le E) (Nat.pow_le_pow_right (by positivity) hEb)
    have hUx : U * x ^ E ≤ 2 ^ (B * b + B) := by
      calc U * x ^ E ≤ 2 ^ B * (2 ^ B) ^ b := Nat.mul_le_mul hUB.le hxE'
        _ = 2 ^ (B * b + B) := by rw [← pow_mul, ← pow_add]; ring_nf
    have hb2 : b ≤ 2 ^ (B * b + B) := by
      have : b < 2 ^ b := Nat.lt_two_pow_self
      have hbB : b ≤ B * b := Nat.le_mul_of_pos_left b (by omega)
      exact le_trans this.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 2 ^ (B * b + B) + 2 ^ (B * b + B) ≤ 2 ^ (B * b + B + 2) := by
      rw [pow_add 2 (B * b + B) 2]; omega
    have : ((U * x ^ E : ℕ) : ℤ) + Y ≤ ((2 ^ (B * b + B) + 2 ^ (B * b + B) : ℕ) : ℤ) := by
      push_cast
      have : ((U * x ^ E : ℕ) : ℤ) ≤ 2 ^ (B * b + B) := by exact_mod_cast hUx
      have : (b : ℤ) ≤ 2 ^ (B * b + B) := by exact_mod_cast hb2
      linarith
    calc ((U * x ^ E : ℕ) : ℤ) + Y ≤ ((2 ^ (B * b + B) + 2 ^ (B * b + B) : ℕ) : ℤ) := this
      _ ≤ 2 ^ (B * b + B + 2) := by exact_mod_cast h4

/-- The next level's bounds keep the separation. The level-`h` range is `[a, 2^b]` with
`b ≤ 2^(a/2)`; the next range is `[2^(a-1), 2^b']` with `b' = B b + B + 2`, and the separation
for it (`b' ≤ 2^(a-1) / 2`, the exponent form of `2^b' ≤ 2^(2^(a-1)/2)`) holds once `a` is large
enough: `B 2^(a/2) + B + 2 ≤ 2^(a-1) / 2`. -/
theorem level_sep {B a b : ℕ} (hb : b ≤ 2 ^ (a / 2))
    (hbig : B * 2 ^ (a / 2) + B + 2 ≤ 2 ^ (a - 1) / 2) :
    B * b + B + 2 ≤ 2 ^ (a - 1) / 2 := by
  have : B * b ≤ B * 2 ^ (a / 2) := Nat.mul_le_mul_left B hb
  omega

/-- A certificate for nested slots: per phase `h` and length `L`, the values a piece makes used
as `x`, `u`, `y` and `z`, and per pair of pieces the pairs `(x, U)` (`Lu = 0`: no `u`, `U = 1`),
each with `x ∤ U`. Values `x`, `u`, `y` are below `2^B`; level-1 exponents lie in
`[zmin, 2^Bz)`. -/
structure NestCert (b : ℕ) (p : List ℕ) where
  B : ℕ
  Bz : ℕ
  zmin : ℕ
  X : ℕ → ℕ → Finset ℕ
  U : ℕ → ℕ → Finset ℕ
  Y : ℕ → ℕ → Finset ℤ
  Z : ℕ → ℕ → Finset ℕ
  W : ℕ → ℕ → ℕ → ℕ → Finset (ℕ × ℕ)
  x_makes : ∀ h L, ∀ x ∈ X h L, Makes b (piece p h L) x
  x_two : ∀ h L, ∀ x ∈ X h L, 2 ≤ x
  x_lt : ∀ h L, ∀ x ∈ X h L, x < 2 ^ B
  x_notpow : ∀ h L, ∀ x ∈ X h L, ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x
  x_disj : ∀ h L L', ∀ x ∈ X h L, x ∈ X h L' → L = L'
  u_makes : ∀ h L, ∀ u ∈ U h L, Makes b (piece p h L) u
  u_two : ∀ h L, ∀ u ∈ U h L, 2 ≤ u
  u_lt : ∀ h L, ∀ u ∈ U h L, u < 2 ^ B
  u_disj : ∀ h L L', ∀ u ∈ U h L, u ∈ U h L' → L = L'
  y_makes : ∀ h L, ∀ y ∈ Y h L, Makes b (piece p h L) y
  y_ne : ∀ h L, ∀ y ∈ Y h L, y ≠ 0
  y_lt : ∀ h L, ∀ y ∈ Y h L, |y| < 2 ^ B
  y_disj : ∀ h L L', ∀ y ∈ Y h L, y ∈ Y h L' → L = L'
  z_makes : ∀ h L, ∀ z ∈ Z h L, Makes b (piece p h L) z
  z_ge : ∀ h L, ∀ z ∈ Z h L, zmin ≤ z
  z_lt : ∀ h L, ∀ z ∈ Z h L, z < 2 ^ Bz
  z_disj : ∀ h L L', ∀ z ∈ Z h L, z ∈ Z h L' → L = L'
  w_x : ∀ h L1 g Lu, ∀ q ∈ W h L1 g Lu, q.1 ∈ X h L1
  w_u : ∀ h L1 g Lu, ∀ q ∈ W h L1 g Lu, q.2 ∈ (if Lu = 0 then {1} else U g Lu)
  w_ndvd : ∀ h L1 g Lu, ∀ q ∈ W h L1 g Lu, ¬ q.1 ∣ q.2

namespace NestCert

variable {b : ℕ} {p : List ℕ} (C : NestCert b p)

/-- A step value `U x^E + Y` (positive in every use, so taken as a natural number). -/
def stepV (U x E : ℕ) (Y : ℤ) : ℕ := (((U * x ^ E : ℕ) : ℤ) + Y).toNat

/-- The level-1 values of the `n` digits from phase `h`: `x^z`. -/
def baseVals (h n : ℕ) : Finset ℕ :=
  (Finset.range n).biUnion fun i =>
    (C.X h (i + 1)).biUnion fun x =>
      (C.Z ((h + (i + 1)) % p.length) (n - (i + 1))).image fun z => x ^ z

/-- The values of level `ℓ` of the `n` digits from phase `h`. At level `ℓ' + 2` the `Y` slot is
absent (`Ly = 0`), `±` a piece value, or `±` a value of level at most `ℓ' + 1`. -/
def lv (ℓ h n : ℕ) : Finset ℕ :=
  match ℓ with
  | 0 => ∅
  | 1 => C.baseVals h n
  | ℓ' + 2 =>
    (Finset.range n).biUnion fun i =>
    (Finset.range n).biUnion fun Lu =>
    (Finset.range n).biUnion fun Ly =>
      if _hlt : i + 1 + Lu + Ly < n then
        (C.W h (i + 1) ((h + (n - (Lu + Ly))) % p.length) Lu).biUnion fun q =>
        (lv (ℓ' + 1) ((h + (i + 1)) % p.length) (n - (i + 1 + Lu + Ly))).biUnion fun E =>
        (if Ly = 0 then ({0} : Finset ℤ) else
          C.Y ((h + (n - Ly)) % p.length) Ly ∪
          (Finset.range (ℓ' + 2)).biUnion fun j =>
            (lv j ((h + (n - Ly)) % p.length) Ly).image (fun v : ℕ => (v : ℤ)) ∪
            (lv j ((h + (n - Ly)) % p.length) Ly).image (fun v : ℕ => -(v : ℤ))).image
          fun Y => stepV q.2 q.1 E Y
      else ∅
termination_by n
decreasing_by all_goals omega

/-- The `Y` options at level `k + 1` (nested from levels `≤ k`), for a `Y` of `Ly` digits at
phase `g`. -/
def yN (k g Ly : ℕ) : Finset ℤ :=
  if Ly = 0 then {0} else
    C.Y g Ly ∪ (Finset.range (k + 1)).biUnion fun j =>
      (C.lv j g Ly).image (fun v : ℕ => (v : ℤ)) ∪ (C.lv j g Ly).image (fun v : ℕ => -(v : ℤ))

theorem mem_baseVals {h n v : ℕ} :
    v ∈ C.baseVals h n ↔ ∃ i < n, ∃ x ∈ C.X h (i + 1),
      ∃ z ∈ C.Z ((h + (i + 1)) % p.length) (n - (i + 1)), x ^ z = v := by
  simp [baseVals]

theorem lv_zero (h n : ℕ) : C.lv 0 h n = ∅ := by rw [lv]

theorem lv_one (h n : ℕ) : C.lv 1 h n = C.baseVals h n := by rw [lv]

theorem mem_lv_succ {k h n v : ℕ} :
    v ∈ C.lv (k + 2) h n ↔
      ∃ i Lu Ly, i + 1 + Lu + Ly < n ∧
        ∃ q ∈ C.W h (i + 1) ((h + (n - (Lu + Ly))) % p.length) Lu,
        ∃ E ∈ C.lv (k + 1) ((h + (i + 1)) % p.length) (n - (i + 1 + Lu + Ly)),
        ∃ Y ∈ C.yN (k + 1) ((h + (n - Ly)) % p.length) Ly, stepV q.2 q.1 E Y = v := by
  rw [lv]
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, Lu, hLu, Ly, hLy, hmem⟩
    by_cases hlt : i + 1 + Lu + Ly < n
    · simp only [hlt, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_image] at hmem
      obtain ⟨q, hq, E, hE, Y, hY, rfl⟩ := hmem
      exact ⟨i, Lu, Ly, hlt, q, hq, E, hE, Y, by rw [yN]; exact hY, rfl⟩
    · simp [hlt] at hmem
  · rintro ⟨i, Lu, Ly, hlt, q, hq, E, hE, Y, hY, rfl⟩
    refine ⟨i, by omega, Lu, by omega, Ly, by omega, ?_⟩
    simp only [hlt, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨q, hq, E, hE, Y, by rw [yN] at hY; exact hY, rfl⟩

theorem mem_yN {k g Ly : ℕ} {Y : ℤ} :
    Y ∈ C.yN k g Ly ↔ (Ly = 0 ∧ Y = 0) ∨ (Ly ≠ 0 ∧ (Y ∈ C.Y g Ly ∨
      ∃ j ≤ k, ∃ v ∈ C.lv j g Ly, Y = v ∨ Y = -(v : ℤ))) := by
  unfold yN
  split_ifs with h0
  · simp [h0]
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, h0,
      false_and, ne_eq, not_false_eq_true, true_and, false_or]
    constructor
    · rintro (hY | ⟨j, hj, ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩⟩)
      · exact Or.inl hY
      · exact Or.inr ⟨j, by omega, v, hv, Or.inl rfl⟩
      · exact Or.inr ⟨j, by omega, v, hv, Or.inr rfl⟩
    · rintro (hY | ⟨j, hj, v, hv, rfl | rfl⟩)
      · exact Or.inl hY
      · exact Or.inr ⟨j, by omega, Or.inl ⟨v, hv, rfl⟩⟩
      · exact Or.inr ⟨j, by omega, Or.inr ⟨v, hv, rfl⟩⟩

/-! ### Level bounds -/

/-- The lower end of level `ℓ`. -/
def lo : ℕ → ℕ
  | 0 => 0
  | 1 => 2 ^ C.zmin
  | ℓ + 2 => 2 ^ (lo (ℓ + 1) - 1)

/-- The upper end of level `ℓ`. -/
def hi : ℕ → ℕ
  | 0 => 0
  | 1 => 2 ^ (C.B * 2 ^ C.Bz)
  | ℓ + 2 => 2 ^ (C.B * hi (ℓ + 1) + C.B + 2)

/-- What the level bounds need of the certificate: `B ≥ 1`, level 1 well inside its range
(`B 2^Bz ≤ 2^zmin / 2`), `2^zmin ≥ 2B + 8`, and `B ≤ zmin` (piece values below every level). -/
structure LevelsOk : Prop where
  hB : 1 ≤ C.B
  h1 : C.B * 2 ^ C.Bz ≤ 2 ^ C.zmin / 2
  hz : 2 * C.B + 8 ≤ 2 ^ C.zmin
  hBz : C.B ≤ C.zmin

/-- `B 2^(a/2) + B + 2 ≤ 2^(a-1) / 2` once `a ≥ 2B + 8`. -/
theorem big_of_large {B a : ℕ} (ha : 2 * B + 8 ≤ a) :
    B * 2 ^ (a / 2) + B + 2 ≤ 2 ^ (a - 1) / 2 := by
  have hB : B < 2 ^ B := Nat.lt_two_pow_self
  have h1 : B * 2 ^ (a / 2) ≤ 2 ^ (B + a / 2) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hB.le
  have h2 : 2 ^ (B + a / 2) ≤ 2 ^ (a - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : B + 2 ≤ 2 ^ (a - 3) := by
    have : B + 2 < 2 ^ (B + 2) := Nat.lt_two_pow_self
    exact le_trans this.le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ (a - 1) / 2 = 2 ^ (a - 3) + 2 ^ (a - 3) := by
    have : 2 ^ (a - 1) = 2 ^ (a - 3) * 2 * 2 := by rw [← pow_succ, ← pow_succ]; congr 1; omega
    rw [this]; omega
  omega

/-- **The levels are separated**: at every level `ℓ ≥ 1`, `2^zmin ≤ lo ℓ`, `2B + 8 ≤ lo ℓ`, and
`hi ℓ ≤ 2^(lo ℓ / 2)`. -/
theorem levels_ok (hL : C.LevelsOk) :
    ∀ ℓ, 1 ≤ ℓ → 2 ^ C.zmin ≤ C.lo ℓ ∧ 2 * C.B + 8 ≤ C.lo ℓ ∧ C.hi ℓ ≤ 2 ^ (C.lo ℓ / 2)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    refine ⟨by simp [lo], by simpa [lo] using hL.hz, ?_⟩
    simp only [hi, lo]
    exact Nat.pow_le_pow_right (by norm_num) hL.h1
  | ℓ + 2, _ => by
    obtain ⟨hz, ha, hh⟩ := levels_ok hL (ℓ + 1) (by omega)
    have hlo : C.lo (ℓ + 2) = 2 ^ (C.lo (ℓ + 1) - 1) := by simp [lo]
    have hhi : C.hi (ℓ + 2) = 2 ^ (C.B * C.hi (ℓ + 1) + C.B + 2) := by simp [hi]
    have hgrow : C.lo (ℓ + 1) ≤ 2 ^ (C.lo (ℓ + 1) - 1) := by
      have := Nat.lt_two_pow_self (n := C.lo (ℓ + 1) - 1); omega
    refine ⟨by rw [hlo]; omega, by rw [hlo]; omega, ?_⟩
    rw [hhi, hlo]
    apply Nat.pow_le_pow_right (by norm_num)
    have := level_sep (B := C.B) hh (big_of_large ha)
    exact this

/-- Level bounds are increasing: `hi j ≤ hi k` for `1 ≤ j ≤ k`. -/
theorem hi_mono (hL : C.LevelsOk) : ∀ k j, 1 ≤ j → j ≤ k → C.hi j ≤ C.hi k
  | 0, j, h1, h2 => absurd h1 (by omega)
  | k + 1, j, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact le_rfl
    · have ih := hi_mono hL k j h1 (by omega)
      refine le_trans ih ?_
      rcases k with _ | k
      · omega
      · have : C.hi (k + 2) = 2 ^ (C.B * C.hi (k + 1) + C.B + 2) := by simp [hi]
        rw [this]
        have hB := hL.hB
        have h3 : C.hi (k + 1) < 2 ^ C.hi (k + 1) := Nat.lt_two_pow_self
        exact le_trans h3.le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-! ### What the values are -/

theorem piece_zero_len (p : List ℕ) (g : ℕ) : piece p g 0 = [] := by simp [piece]

/-- The `u` slot multiplies (absent: by 1, no digits). -/
theorem makes_mul_opt {s : List ℕ} {a : ℚ} (hs : Makes b s a) {g Lu U : ℕ}
    (hU : U ∈ (if Lu = 0 then ({1} : Finset ℕ) else C.U g Lu)) :
    Makes b (s ++ piece p g Lu) (a * U) := by
  split_ifs at hU with h0
  · rw [Finset.mem_singleton] at hU
    subst hU; subst h0
    simpa [piece_zero_len] using hs
  · exact hs.mul (C.u_makes g Lu U hU)

theorem one_le_of_mem_u {g Lu U : ℕ}
    (hU : U ∈ (if Lu = 0 then ({1} : Finset ℕ) else C.U g Lu)) : 1 ≤ U ∧ U < 2 ^ C.B ∨ U = 1 := by
  split_ifs at hU
  · simp at hU; exact Or.inr hU
  · exact Or.inl ⟨by have := C.u_two g Lu U hU; omega, C.u_lt g Lu U hU⟩

/-- **What the values are**: a value of level `ℓ` of the `n` digits from phase `h` is made by
those digits and lies in `[lo ℓ, hi ℓ]` (and `ℓ ≥ 1`). -/
theorem lv_spec (hL : C.LevelsOk) (n : ℕ) :
    ∀ ℓ h, ∀ v ∈ C.lv ℓ h n,
      1 ≤ ℓ ∧ Makes b (piece p h n) v ∧ C.lo ℓ ≤ v ∧ v ≤ C.hi ℓ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ℓ h v hv
  have hB := hL.hB
  rcases ℓ with _ | _ | k
  · rw [lv_zero] at hv; simp at hv
  · -- level 1: x^z
    rw [lv_one] at hv
    obtain ⟨i, hin, x, hx, z, hz, rfl⟩ := C.mem_baseVals.mp hv
    have hx2 := C.x_two h (i + 1) x hx
    have hxB := C.x_lt h (i + 1) x hx
    have hzB := C.z_lt _ _ z hz
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · have := (C.x_makes h (i + 1) x hx).pow (C.z_makes _ _ z hz) (Or.inl (by positivity))
      rw [← piece_add] at this
      rw [show i + 1 + (n - (i + 1)) = n by omega] at this
      exact_mod_cast this
    · simp only [NestCert.lo]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (C.z_ge _ _ z hz))
        (Nat.pow_le_pow_left hx2 z)
    · simp only [NestCert.hi]
      calc x ^ z ≤ (2 ^ C.B) ^ z := Nat.pow_le_pow_left hxB.le z
        _ ≤ (2 ^ C.B) ^ (2 ^ C.Bz) := Nat.pow_le_pow_right (by positivity) hzB.le
        _ = 2 ^ (C.B * 2 ^ C.Bz) := by rw [← pow_mul]
  · -- level k + 2: U x^E + Y
    obtain ⟨i, Lu, Ly, hlt, q, hq, E, hE, Y, hY, rfl⟩ := C.mem_lv_succ.mp hv
    set m := n - (i + 1 + Lu + Ly) with hm
    obtain ⟨-, hEm, hElo, hEhi⟩ := ih m (by omega) (k + 1) _ E hE
    have hx := C.w_x _ _ _ _ q hq
    have hx2 := C.x_two h (i + 1) q.1 hx
    have hxB := C.x_lt h (i + 1) q.1 hx
    have hUmem := C.w_u _ _ _ _ q hq
    have hU : 1 ≤ q.2 ∧ q.2 < 2 ^ C.B := by
      rcases C.one_le_of_mem_u hUmem with h1 | h1
      · exact h1
      · rw [h1]; exact ⟨le_rfl, Nat.one_lt_two_pow (by omega)⟩
    obtain ⟨hz, ha, hsep⟩ := C.levels_ok hL (k + 1) (by omega)
    -- |Y| ≤ hi (k + 1), and Y is made by its digits
    have hBhi : 2 ^ C.B ≤ C.hi (k + 1) := by
      have h1 : C.hi 1 ≤ C.hi (k + 1) := C.hi_mono hL (k + 1) 1 le_rfl (by omega)
      have h2 : 2 ^ C.B ≤ C.hi 1 := by
        simp only [NestCert.hi]
        apply Nat.pow_le_pow_right (by norm_num)
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega
    have hYspec : |Y| ≤ C.hi (k + 1) ∧
        Makes b (piece p ((h + (n - Ly)) % p.length) Ly) Y ∨ (Ly = 0 ∧ Y = 0) := by
      rcases C.mem_yN.mp hY with ⟨h0, rfl⟩ | ⟨h0, hYp | ⟨j, hj, w, hw, hYw⟩⟩
      · exact Or.inr ⟨h0, rfl⟩
      · left
        refine ⟨?_, C.y_makes _ _ Y hYp⟩
        have := C.y_lt _ _ Y hYp
        have : (2 : ℤ) ^ C.B ≤ (C.hi (k + 1) : ℤ) := by exact_mod_cast hBhi
        linarith
      · left
        obtain ⟨hj1, hwm, -, hwhi⟩ := ih Ly (by omega) j _ w hw
        have hwle : w ≤ C.hi (k + 1) := le_trans hwhi (C.hi_mono hL (k + 1) j hj1 hj)
        rcases hYw with rfl | rfl
        · refine ⟨?_, by exact_mod_cast hwm⟩
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast hwle
        · refine ⟨?_, by have := hwm.neg; push_cast; exact this⟩
          rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hwle
    have hYabs : |Y| ≤ C.hi (k + 1) := by
      rcases hYspec with ⟨h1, -⟩ | ⟨-, rfl⟩
      · exact h1
      · simp
    -- the size bounds
    have hlo1 : 1 ≤ C.lo (k + 1) := le_trans (Nat.one_le_two_pow) hz
    have hsep' : C.hi (k + 1) < 2 ^ (C.lo (k + 1) - 1) :=
      lt_of_le_of_lt hsep (Nat.pow_lt_pow_right (by norm_num) (by omega))
    obtain ⟨hvlo, hvhi⟩ := level_step hB hlo1 hElo hEhi hU.1 hU.2 hx2 hxB hYabs hsep'
    have hval : ((stepV q.2 q.1 E Y : ℕ) : ℤ) = ((q.2 * q.1 ^ E : ℕ) : ℤ) + Y := by
      unfold stepV
      apply Int.toNat_of_nonneg
      have : (0 : ℤ) ≤ 2 ^ (C.lo (k + 1) - 1) := by positivity
      linarith
    refine ⟨by omega, ?_, ?_, ?_⟩
    · -- the digits: x, then E's, then u, then Y
      have h1 := (C.x_makes h (i + 1) q.1 hx).pow hEm (Or.inl (by positivity))
      rw [← piece_add] at h1
      have h2 := C.makes_mul_opt h1 hUmem
      rw [show (h + (n - (Lu + Ly))) % p.length = (h + (i + 1 + m)) % p.length by
        congr 1; omega, ← piece_add] at h2
      have hq' : ((stepV q.2 q.1 E Y : ℕ) : ℚ) = (q.1 : ℚ) ^ E * q.2 + Y := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hval
        push_cast at this
        rw [this]; ring
      rw [hq']
      rcases hYspec with ⟨-, hYm⟩ | ⟨h0, rfl⟩
      · have h3 := h2.add hYm
        rw [show (h + (n - Ly)) % p.length = (h + (i + 1 + m + Lu)) % p.length by
          congr 1; omega, ← piece_add, show i + 1 + m + Lu + Ly = n by omega] at h3
        exact h3
      · subst h0
        rw [show i + 1 + m + Lu = n by omega] at h2
        simpa using h2
    · have : ((C.lo (k + 2) : ℕ) : ℤ) ≤ ((stepV q.2 q.1 E Y : ℕ) : ℤ) := by
        rw [hval]; simp only [NestCert.lo]; push_cast; exact hvlo
      exact_mod_cast this
    · have : ((stepV q.2 q.1 E Y : ℕ) : ℤ) ≤ ((C.hi (k + 2) : ℕ) : ℤ) := by
        rw [hval]; simp only [NestCert.hi]; push_cast; exact hvhi
      exact_mod_cast this

/-! ### Reading a value back -/

/-- What decoding by levels needs: a lower bound `f` for linear forms in logarithms of values
below `2^B`, and a threshold `Eth ≤ 2^zmin` from which it beats a `y` up to half the exponent
(`matveev_threshold` gives one from Matveev's theorem; `decoder64` and `decoder4096` below). -/
structure NestDecoder (B zmin : ℕ) where
  f : ℕ → ℝ
  hf : LinFormBound B f
  hfa : Antitone f
  Eth : ℕ
  hthr : ∀ T E, 2 * T ≤ E + 2 → Eth ≤ E → (2 : ℝ) ^ (T + 2) / 2 ^ E < f (B * (E + 1) + 1)
  hz : Eth ≤ 2 ^ zmin
  hzB : B ^ 2 ≤ 2 ^ zmin

theorem lo_le_succ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : C.lo ℓ ≤ C.lo (ℓ + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have : C.lo (k + 2) = 2 ^ (C.lo (k + 1) - 1) := by simp [lo]
  rw [this]
  have := Nat.lt_two_pow_self (n := C.lo (k + 1) - 1)
  omega

theorem lo_mono : ∀ k j, 1 ≤ j → j ≤ k → C.lo j ≤ C.lo k
  | 0, j, h1, h2 => absurd h1 (by omega)
  | k + 1, j, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact le_rfl
    · exact le_trans (lo_mono k j h1 (by omega)) (C.lo_le_succ k (by omega))

theorem hi_lt_lo_succ (hL : C.LevelsOk) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : C.hi ℓ < C.lo (ℓ + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨-, ha, hsep⟩ := C.levels_ok hL (k + 1) (by omega)
  have : C.lo (k + 2) = 2 ^ (C.lo (k + 1) - 1) := by simp [lo]
  rw [this]
  exact lt_of_le_of_lt hsep (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- A value lies in one level's range only. -/
theorem level_eq (hL : C.LevelsOk) {ℓ ℓ' v : ℕ} (h1 : 1 ≤ ℓ) (h1' : 1 ≤ ℓ')
    (hv : C.lo ℓ ≤ v ∧ v ≤ C.hi ℓ) (hv' : C.lo ℓ' ≤ v ∧ v ≤ C.hi ℓ') : ℓ = ℓ' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := C.hi_lt_lo_succ hL ℓ h1
    have := C.lo_mono ℓ' (ℓ + 1) (by omega) hlt
    omega
  · have := C.hi_lt_lo_succ hL ℓ' h1'
    have := C.lo_mono ℓ (ℓ' + 1) (by omega) hlt
    omega

/-- The `Y` options, sorted: absent, a piece value, or `±` a value of a level `1 ≤ j ≤ k + 1`
(at least `2^zmin`, at most `hi (k + 1)`). -/
theorem yN_cases (hL : C.LevelsOk) {k g Ly : ℕ} {Y : ℤ} (hY : Y ∈ C.yN (k + 1) g Ly) :
    (Ly = 0 ∧ Y = 0) ∨ (Ly ≠ 0 ∧ Y ∈ C.Y g Ly ∧ |Y| < 2 ^ C.B) ∨
      (Ly ≠ 0 ∧ ∃ j, 1 ≤ j ∧ j ≤ k + 1 ∧ ∃ w ∈ C.lv j g Ly, (Y = w ∨ Y = -(w : ℤ)) ∧
        2 ^ C.zmin ≤ w ∧ w ≤ C.hi (k + 1)) := by
  rcases C.mem_yN.mp hY with h | ⟨h0, hp | ⟨j, hj, w, hw, hYw⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h0, hp, C.y_lt _ _ Y hp⟩)
  · obtain ⟨hj1, -, hwlo, hwhi⟩ := C.lv_spec hL Ly j g w hw
    refine Or.inr (Or.inr ⟨h0, j, hj1, hj, w, hw, hYw, ?_, ?_⟩)
    · exact le_trans (by simpa [lo] using C.lo_mono j 1 le_rfl hj1) hwlo
    · exact le_trans hwhi (C.hi_mono hL (k + 1) j hj1 hj)

theorem abs_le_of_mem_yN (hL : C.LevelsOk) {k g Ly : ℕ} {Y : ℤ} (hY : Y ∈ C.yN (k + 1) g Ly) :
    |Y| ≤ C.hi (k + 1) := by
  have hBhi : 2 ^ C.B ≤ C.hi (k + 1) := by
    have h1 : C.hi 1 ≤ C.hi (k + 1) := C.hi_mono hL (k + 1) 1 le_rfl (by omega)
    have h2 : 2 ^ C.B ≤ C.hi 1 := by
      simp only [NestCert.hi]
      apply Nat.pow_le_pow_right (by norm_num)
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  rcases C.yN_cases hL hY with ⟨-, rfl⟩ | ⟨-, -, hlt⟩ | ⟨-, j, -, -, w, -, hYw, -, hwhi⟩
  · simp
  · have : (2 : ℤ) ^ C.B ≤ (C.hi (k + 1) : ℤ) := by exact_mod_cast hBhi
    linarith
  · rcases hYw with rfl | rfl
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hwhi
    · rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hwhi

theorem u_bounds (hL : C.LevelsOk) {h L1 g Lu : ℕ} {q : ℕ × ℕ} (hq : q ∈ C.W h L1 g Lu) :
    1 ≤ q.2 ∧ q.2 < 2 ^ C.B := by
  rcases C.one_le_of_mem_u (C.w_u _ _ _ _ q hq) with h1 | h1
  · exact h1
  · rw [h1]; exact ⟨le_rfl, Nat.one_lt_two_pow (by have := hL.hB; omega)⟩

/-- The value of a level-`(k+2)` layout, in `ℤ`. -/
theorem stepV_val (hL : C.LevelsOk) {k h i g Lu g' m g'' Ly : ℕ} {q : ℕ × ℕ} {E : ℕ} {Y : ℤ}
    (hq : q ∈ C.W h (i + 1) g Lu) (hE : E ∈ C.lv (k + 1) g' m)
    (hY : Y ∈ C.yN (k + 1) g'' Ly) :
    ((stepV q.2 q.1 E Y : ℕ) : ℤ) = ((q.2 * q.1 ^ E : ℕ) : ℤ) + Y := by
  have hB := hL.hB
  obtain ⟨-, -, hElo, hEhi⟩ := C.lv_spec hL m (k + 1) g' E hE
  have hx := C.w_x _ _ _ _ q hq
  have hU := C.u_bounds hL hq
  obtain ⟨hz, ha, hsep⟩ := C.levels_ok hL (k + 1) (by omega)
  have hsep' : C.hi (k + 1) < 2 ^ (C.lo (k + 1) - 1) :=
    lt_of_le_of_lt hsep (Nat.pow_lt_pow_right (by norm_num) (by omega))
  obtain ⟨hvlo, -⟩ := level_step hB (le_trans Nat.one_le_two_pow hz) hElo hEhi hU.1 hU.2
    (C.x_two _ _ _ hx) (C.x_lt _ _ _ hx) (C.abs_le_of_mem_yN hL hY) hsep'
  unfold stepV
  apply Int.toNat_of_nonneg
  have : (0 : ℤ) ≤ 2 ^ (C.lo (k + 1) - 1) := by positivity
  linarith

/-- **Decoding one level** (the paper's Theorem A.3 at one level): two level-`(k+2)` layouts with
equal values have the same pair, the same `E` and the same `Y`. -/
theorem step_decode (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin)
    {k h i i' g g' Lu Lu' ge ge' m m' gy gy' Ly Ly' : ℕ} {q q' : ℕ × ℕ} {E E' : ℕ} {Y Y' : ℤ}
    (hq : q ∈ C.W h (i + 1) g Lu) (hq' : q' ∈ C.W h (i' + 1) g' Lu')
    (hE : E ∈ C.lv (k + 1) ge m) (hE' : E' ∈ C.lv (k + 1) ge' m')
    (hY : Y ∈ C.yN (k + 1) gy Ly) (hY' : Y' ∈ C.yN (k + 1) gy' Ly')
    (heq : stepV q.2 q.1 E Y = stepV q'.2 q'.1 E' Y') :
    q = q' ∧ E = E' ∧ Y = Y' := by
  have hv := C.stepV_val hL hq hE hY
  have hv' := C.stepV_val hL hq' hE' hY'
  obtain ⟨-, -, hElo, -⟩ := C.lv_spec hL m (k + 1) ge E hE
  obtain ⟨-, -, hElo', -⟩ := C.lv_spec hL m' (k + 1) ge' E' hE'
  obtain ⟨hz, ha, hsep⟩ := C.levels_ok hL (k + 1) (by omega)
  set lo1 := C.lo (k + 1) with hlo1
  have hx := C.w_x _ _ _ _ q hq
  have hx' := C.w_x _ _ _ _ q' hq'
  have hU := C.u_bounds hL hq
  have hU' := C.u_bounds hL hq'
  -- |Y|, |Y'| < 2^T with T = lo / 2 + 1
  have hYT : ∀ {Z : ℤ}, |Z| ≤ C.hi (k + 1) → |Z| < 2 ^ (lo1 / 2 + 1) := by
    intro Z hZ
    have : (C.hi (k + 1) : ℤ) ≤ 2 ^ (lo1 / 2) := by exact_mod_cast hsep
    have : (2 : ℤ) ^ (lo1 / 2) < 2 ^ (lo1 / 2 + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hprod : q.1 ^ E * q.2 = q'.1 ^ E' * q'.2 := by
    refine decode_sums (B := C.B) (T := lo1 / 2 + 1) D.hf D.hfa (E₀ := lo1) (by omega)
      (fun E hE => D.hthr _ E (by omega) (le_trans (le_trans D.hz hz) hE))
      (C.x_two _ _ _ hx) (C.x_two _ _ _ hx') (C.x_lt _ _ _ hx) (C.x_lt _ _ _ hx')
      hU.1 hU'.1 hU.2 hU'.2 (hYT (C.abs_le_of_mem_yN hL hY)) (hYT (C.abs_le_of_mem_yN hL hY'))
      hElo hElo' ?_
    rw [mul_comm (q.1 ^ E), mul_comm (q'.1 ^ E'), ← hv, ← hv', heq]
  have hB2 : C.B ^ 2 ≤ lo1 := le_trans D.hzB hz
  obtain ⟨h1, h2, h3⟩ := decode_products (C.x_two _ _ _ hx) (C.x_two _ _ _ hx')
    (C.x_lt _ _ _ hx) (C.x_lt _ _ _ hx') (C.x_notpow _ _ _ hx) (C.x_notpow _ _ _ hx')
    hU.1 hU'.1 hU.2 hU'.2 (C.w_ndvd _ _ _ _ q hq) (C.w_ndvd _ _ _ _ q' hq')
    (le_trans hB2 hElo) (le_trans hB2 hElo') hprod
  have hqq : q = q' := Prod.ext h1 h3
  subst hqq; subst h2
  refine ⟨rfl, rfl, ?_⟩
  have : ((stepV q.2 q.1 E Y : ℕ) : ℤ) = ((stepV q.2 q.1 E Y' : ℕ) : ℤ) := by rw [heq]
  rw [hv, hv'] at this
  linarith

/-- The `u` slot's length is read back from its value. -/
theorem lu_eq {g Lu Lu' U : ℕ} (h1 : U ∈ (if Lu = 0 then ({1} : Finset ℕ) else C.U g Lu))
    (h2 : U ∈ (if Lu' = 0 then ({1} : Finset ℕ) else C.U g Lu')) : Lu = Lu' := by
  split_ifs at h1 h2 with ha hb hb
  · omega
  · simp at h1; have := C.u_two g Lu' U h2; omega
  · simp at h2; have := C.u_two g Lu U h1; omega
  · exact C.u_disj g Lu Lu' U h1 h2

/-- The `Y` slot's length is read back from its value, given that nested values of these lengths
are read back. -/
theorem ly_eq (hL : C.LevelsOk) {k g Ly Ly' : ℕ} {Y : ℤ} (h1 : Y ∈ C.yN (k + 1) g Ly)
    (h2 : Y ∈ C.yN (k + 1) g Ly')
    (hu : ∀ j j' w, w ∈ C.lv j g Ly → w ∈ C.lv j' g Ly' → Ly = Ly') : Ly = Ly' := by
  have hBz : (2 : ℤ) ^ C.B ≤ 2 ^ C.zmin := pow_le_pow_right₀ (by norm_num) hL.hBz
  rcases C.yN_cases hL h1 with ⟨ha, rfl⟩ | ⟨ha, hpa, hlta⟩ | ⟨ha, j, -, -, w, hw, hYw, hwz, -⟩ <;>
  rcases C.yN_cases hL h2 with ⟨hb, hY0⟩ | ⟨hb, hpb, hltb⟩ | ⟨hb, j', -, -, w', hw', hYw', hwz', -⟩
  · omega
  · exact absurd rfl (C.y_ne g Ly' 0 hpb)
  · have : (0 : ℤ) < w' := by have : (1 : ℕ) ≤ w' := le_trans Nat.one_le_two_pow hwz'; omega
    rcases hYw' with h | h <;> omega
  · exact absurd hY0 (C.y_ne g Ly Y hpa)
  · exact C.y_disj g Ly Ly' Y hpa hpb
  · have hw'z : ((2 ^ C.zmin : ℕ) : ℤ) ≤ (w' : ℤ) := by exact_mod_cast hwz'
    push_cast at hw'z
    have : |Y| = w' := by rcases hYw' with rfl | rfl <;> simp
    linarith
  · have : (0 : ℤ) < w := by have : (1 : ℕ) ≤ w := le_trans Nat.one_le_two_pow hwz; omega
    rcases hYw with h | h <;> omega
  · have hwz2 : ((2 ^ C.zmin : ℕ) : ℤ) ≤ (w : ℤ) := by exact_mod_cast hwz
    push_cast at hwz2
    have : |Y| = w := by rcases hYw with rfl | rfl <;> simp
    linarith
  · have hpos : (0 : ℤ) < w := by have : (1 : ℕ) ≤ w := le_trans Nat.one_le_two_pow hwz; omega
    have hpos' : (0 : ℤ) < w' := by have : (1 : ℕ) ≤ w' := le_trans Nat.one_le_two_pow hwz'; omega
    have hww : w = w' := by rcases hYw with h | h <;> rcases hYw' with h' | h' <;> omega
    subst hww
    exact hu j j' w hw hw'

/-- **A value determines its level and its length** (for a given start phase). -/
theorem lv_unique (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin) (n : ℕ) :
    ∀ ℓ ℓ' h n' v, v ∈ C.lv ℓ h n → v ∈ C.lv ℓ' h n' → ℓ = ℓ' ∧ n = n' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ℓ ℓ' h n' v hv hv'
  obtain ⟨h1, -, hlo, hhi⟩ := C.lv_spec hL n ℓ h v hv
  obtain ⟨h1', -, hlo', hhi'⟩ := C.lv_spec hL n' ℓ' h v hv'
  have hℓ := C.level_eq hL h1 h1' ⟨hlo, hhi⟩ ⟨hlo', hhi'⟩
  subst hℓ
  refine ⟨rfl, ?_⟩
  rcases ℓ with _ | _ | k
  · omega
  · -- level 1
    rw [lv_one] at hv hv'
    obtain ⟨i, hin, x, hx, z, hz, hxz⟩ := C.mem_baseVals.mp hv
    obtain ⟨i', hin', x', hx', z', hz', hxz'⟩ := C.mem_baseVals.mp hv'
    have hz1 : 1 ≤ z := le_trans (le_trans hL.hB hL.hBz) (C.z_ge _ _ z hz)
    have hz1' : 1 ≤ z' := le_trans (le_trans hL.hB hL.hBz) (C.z_ge _ _ z' hz')
    obtain ⟨rfl, rfl⟩ := pow_inj_of_not_pow (C.x_notpow _ _ _ hx) (C.x_notpow _ _ _ hx')
      hz1 hz1' (hxz.trans hxz'.symm)
    have hii := C.x_disj h (i + 1) (i' + 1) x hx hx'
    have hi : i = i' := by omega
    subst hi
    have := C.z_disj _ _ _ z hz hz'
    omega
  · -- level k + 2
    obtain ⟨i, Lu, Ly, hlt, q, hq, E, hE, Y, hY, rfl⟩ := C.mem_lv_succ.mp hv
    obtain ⟨i', Lu', Ly', hlt', q', hq', E', hE', Y', hY', heq⟩ := C.mem_lv_succ.mp hv'
    obtain ⟨rfl, rfl, rfl⟩ := C.step_decode hL D hq hq' hE hE' hY hY' heq.symm
    have hii := C.x_disj h (i + 1) (i' + 1) q.1 (C.w_x _ _ _ _ q hq) (C.w_x _ _ _ _ q hq')
    have hi : i = i' := by omega
    subst hi
    have hm := (ih _ (by omega) (k + 1) (k + 1) _ _ E hE hE').2
    have hLu : Lu = Lu' := by
      have hg : (h + (n - (Lu + Ly))) % p.length = (h + (n' - (Lu' + Ly'))) % p.length := by
        congr 1; omega
      have h2 := C.w_u _ _ _ _ q hq'
      rw [← hg] at h2
      exact C.lu_eq (C.w_u _ _ _ _ q hq) h2
    subst hLu
    have hLy : Ly = Ly' := by
      have hg : (h + (n - Ly)) % p.length = (h + (n' - Ly')) % p.length := by congr 1; omega
      rw [← hg] at hY'
      exact C.ly_eq hL hY hY' (fun j j' w hw hw' => (ih Ly (by omega) j j' _ Ly' w hw hw').2)
    omega

/-! ### Counting the layouts of one level -/

/-- A value of a level `j ≥ 1` is at least `2^zmin`. -/
theorem two_pow_le_of_mem_lv (hL : C.LevelsOk) {j g L w : ℕ} (hw : w ∈ C.lv j g L) :
    2 ^ C.zmin ≤ w := by
  obtain ⟨hj1, -, hwlo, -⟩ := C.lv_spec hL L j g w hw
  exact le_trans (by simpa [lo] using C.lo_mono j 1 le_rfl hj1) hwlo

/-- The `Y` options are at least as many as the piece values plus twice the nested values. -/
theorem card_yN_ge (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin) {k g Ly : ℕ} (h0 : Ly ≠ 0) :
    (C.Y g Ly).card + 2 * ∑ j ∈ Finset.range (k + 2), (C.lv j g Ly).card ≤
      (C.yN (k + 1) g Ly).card := by
  have hBz : (2 : ℤ) ^ C.B ≤ 2 ^ C.zmin := pow_le_pow_right₀ (by norm_num) hL.hBz
  have hpos : ∀ {j w}, w ∈ C.lv j g Ly → (2 : ℤ) ^ C.zmin ≤ (w : ℤ) := by
    intro j w hw; exact_mod_cast C.two_pow_le_of_mem_lv hL hw
  unfold yN
  simp only [h0, ↓reduceIte]
  rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
  · apply le_of_eq
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
      exact_mod_cast h), Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    · ring
    · rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_image] at ha ha'
      obtain ⟨w, hw, rfl⟩ := ha
      obtain ⟨w', hw', hww⟩ := ha'
      have := hpos hw; have := hpos hw'
      have : (0 : ℤ) < 2 ^ C.zmin := by positivity
      omega
  · intro j _ j' _ hjj
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_union, Finset.mem_image] at ha ha'
    have hsame : ∀ {w w' : ℕ}, w ∈ C.lv j g Ly → w' ∈ C.lv j' g Ly →
        ((w : ℤ) = w' ∨ (w : ℤ) = -(w' : ℤ)) → False := by
      intro w w' hw hw' hcase
      have h1 := hpos hw; have h2 := hpos hw'
      have : (0 : ℤ) < 2 ^ C.zmin := by positivity
      have hww : w = w' := by rcases hcase with h | h <;> omega
      subst hww
      exact hjj (C.lv_unique hL D Ly j j' g Ly w hw hw').1
    rcases ha with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> rcases ha' with ⟨w', hw', hww⟩ | ⟨w', hw', hww⟩
    · exact hsame hw hw' (Or.inl hww.symm)
    · exact hsame hw hw' (Or.inr (by linarith))
    · exact hsame hw hw' (Or.inr (by linarith))
    · exact hsame hw hw' (Or.inl (by linarith))
  · rw [Finset.disjoint_left]
    intro a ha ha'
    have hlt := C.y_lt g Ly a ha
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at ha'
    obtain ⟨j, -, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩⟩ := ha'
    · have := hpos hw
      rw [abs_of_nonneg (by positivity)] at hlt
      linarith
    · have := hpos hw
      rw [abs_neg, abs_of_nonneg (by positivity)] at hlt
      linarith

/-- The slot lengths `(i, Lu, Ly)` (the `x` piece has length `i + 1`) that leave room for `E`. -/
def tri (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
    fun t => t.1 + 1 + t.2.1 + t.2.2 < n

/-- **Level 1**: at least `Σ |X| |Z|` values. -/
theorem card_lv_one_ge (hL : C.LevelsOk) (h n : ℕ) :
    ∑ i ∈ Finset.range n,
      (C.X h (i + 1)).card * (C.Z ((h + (i + 1)) % p.length) (n - (i + 1))).card ≤
      (C.lv 1 h n).card := by
  set Sb := (Finset.range n).sigma fun i =>
    C.X h (i + 1) ×ˢ C.Z ((h + (i + 1)) % p.length) (n - (i + 1)) with hSbdef
  have hSb : Sb.card = ∑ i ∈ Finset.range n,
      (C.X h (i + 1)).card * (C.Z ((h + (i + 1)) % p.length) (n - (i + 1))).card := by
    simp [hSbdef, Finset.card_sigma, Finset.card_product]
  rw [← hSb, lv_one]
  apply Finset.card_le_card_of_injOn (fun q => q.2.1 ^ q.2.2)
  · rintro ⟨i, x, z⟩ hq
    simp only [Finset.mem_coe, hSbdef, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_product] at hq
    exact C.mem_baseVals.mpr ⟨i, hq.1, x, hq.2.1, z, hq.2.2, rfl⟩
  · rintro ⟨i, x, z⟩ hq ⟨i', x', z'⟩ hq' heq
    simp only [Finset.mem_coe, hSbdef, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_product] at hq hq'
    have hz1 : 1 ≤ z := le_trans (le_trans hL.hB hL.hBz) (C.z_ge _ _ z hq.2.2)
    have hz1' : 1 ≤ z' := le_trans (le_trans hL.hB hL.hBz) (C.z_ge _ _ z' hq'.2.2)
    obtain ⟨rfl, rfl⟩ := pow_inj_of_not_pow (C.x_notpow _ _ x hq.2.1)
      (C.x_notpow _ _ x' hq'.2.1) hz1 hz1' heq
    have hii : i + 1 = i' + 1 := C.x_disj h _ _ x hq.2.1 hq'.2.1
    obtain rfl : i = i' := by omega
    rfl

/-- **Level `k + 2`**: at least `Σ |W| |level k+1| |Y options|` values. -/
theorem card_lv_succ_ge (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin) (k h n : ℕ) :
    ∑ t ∈ tri n,
      (C.W h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % p.length) t.2.1).card *
      ((C.lv (k + 1) ((h + (t.1 + 1)) % p.length) (n - (t.1 + 1 + t.2.1 + t.2.2))).card *
        (C.yN (k + 1) ((h + (n - t.2.2)) % p.length) t.2.2).card) ≤
      (C.lv (k + 2) h n).card := by
  set S := (tri n).sigma fun t =>
    C.W h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % p.length) t.2.1 ×ˢ
      (C.lv (k + 1) ((h + (t.1 + 1)) % p.length) (n - (t.1 + 1 + t.2.1 + t.2.2)) ×ˢ
        C.yN (k + 1) ((h + (n - t.2.2)) % p.length) t.2.2) with hSdef
  have hS : S.card = ∑ t ∈ tri n,
      (C.W h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % p.length) t.2.1).card *
      ((C.lv (k + 1) ((h + (t.1 + 1)) % p.length) (n - (t.1 + 1 + t.2.1 + t.2.2))).card *
        (C.yN (k + 1) ((h + (n - t.2.2)) % p.length) t.2.2).card) := by
    simp [hSdef, Finset.card_sigma, Finset.card_product]
  rw [← hS]
  apply Finset.card_le_card_of_injOn (fun s => stepV s.2.1.2 s.2.1.1 s.2.2.1 s.2.2.2)
  · rintro ⟨⟨i, Lu, Ly⟩, q, E, Y⟩ hs
    simp only [Finset.mem_coe, hSdef, Finset.mem_sigma, tri, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hs
    obtain ⟨⟨-, hlt⟩, hq, hE, hY⟩ := hs
    exact C.mem_lv_succ.mpr ⟨i, Lu, Ly, hlt, q, hq, E, hE, Y, hY, rfl⟩
  · rintro ⟨⟨i, Lu, Ly⟩, q, E, Y⟩ hs ⟨⟨i', Lu', Ly'⟩, q', E', Y'⟩ hs' heq
    simp only [Finset.mem_coe, hSdef, Finset.mem_sigma, tri, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hs hs'
    obtain ⟨⟨-, hlt⟩, hq, hE, hY⟩ := hs
    obtain ⟨⟨-, hlt'⟩, hq', hE', hY'⟩ := hs'
    obtain ⟨rfl, rfl, rfl⟩ := C.step_decode hL D hq hq' hE hE' hY hY' heq
    have hii := C.x_disj h (i + 1) (i' + 1) q.1 (C.w_x _ _ _ _ q hq) (C.w_x _ _ _ _ q hq')
    obtain rfl : i = i' := by omega
    have hm := (C.lv_unique hL D _ (k + 1) (k + 1) _ _ E hE hE').2
    have hLu : Lu = Lu' := by
      have hg : (h + (n - (Lu + Ly))) % p.length = (h + (n - (Lu' + Ly'))) % p.length := by
        congr 1; omega
      have h2 := C.w_u _ _ _ _ q hq'
      rw [← hg] at h2
      exact C.lu_eq (C.w_u _ _ _ _ q hq) h2
    subst hLu
    have hLy : Ly = Ly' := by omega
    subst hLy
    rfl

end NestCert

/-! ### The count of layouts by level -/

/-- Plain numbers behind the count: `base h L1 L` for the level-1 pairs `(x, z)`, `w h L1 g Lu`
for the pairs `(x, U)`, `yc g Ly` for the piece values of the `y` slot. -/
structure NestCounts where
  base : ℕ → ℕ → ℕ → ℕ
  w : ℕ → ℕ → ℕ → ℕ → ℕ
  yc : ℕ → ℕ → ℕ

/-- The number of layouts of level `ℓ` of `n` digits from phase `h` (the paper's recursion): level
`k + 2` uses `E` of level `k + 1` and a `Y` that is absent, a piece value, or `±` a value of a
level up to `k + 1`. -/
def nestG (P : ℕ) (K : NestCounts) (ℓ h n : ℕ) : ℕ :=
  match ℓ with
  | 0 => 0
  | 1 => ∑ i ∈ Finset.range n, K.base h (i + 1) (n - (i + 1))
  | k + 2 =>
    ∑ t ∈ Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n),
      if _hlt : t.1 + 1 + t.2.1 + t.2.2 < n then
        K.w h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % P) t.2.1 *
          (nestG P K (k + 1) ((h + (t.1 + 1)) % P) (n - (t.1 + 1 + t.2.1 + t.2.2)) *
            (if t.2.2 = 0 then 1 else
              K.yc ((h + (n - t.2.2)) % P) t.2.2 +
                2 * ∑ j ∈ (Finset.range (k + 2)).attach,
                  nestG P K j.1 ((h + (n - t.2.2)) % P) t.2.2))
      else 0
termination_by n
decreasing_by all_goals omega

namespace NestCert

variable {b : ℕ} {p : List ℕ} {C : NestCert b p}

/-- **The count is a lower bound for the number of distinct values of each level.** -/
theorem nestG_le_card (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin) (K : NestCounts)
    (hbase : ∀ h L1 L, K.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % p.length) L).card)
    (hw : ∀ h L1 g Lu, K.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
    (hy : ∀ g Ly, K.yc g Ly ≤ (C.Y g Ly).card) (n : ℕ) :
    ∀ ℓ h, nestG p.length K ℓ h n ≤ (C.lv ℓ h n).card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ℓ h
  rcases ℓ with _ | _ | k
  · simp [nestG]
  · rw [nestG]
    refine le_trans ?_ (C.card_lv_one_ge hL h n)
    exact Finset.sum_le_sum fun i _ => hbase _ _ _
  · rw [nestG]
    refine le_trans ?_ (C.card_lv_succ_ge hL D k h n)
    rw [tri, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro t _
    by_cases hlt : t.1 + 1 + t.2.1 + t.2.2 < n
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      apply Nat.mul_le_mul (hw _ _ _ _)
      apply Nat.mul_le_mul (ih _ (by omega) _ _)
      by_cases h0 : t.2.2 = 0
      · simp [yN, h0]
      · simp only [h0, ↓reduceIte]
        refine le_trans ?_ (C.card_yN_ge hL D h0)
        apply add_le_add (hy _ _)
        apply Nat.mul_le_mul_left
        rw [Finset.sum_attach (Finset.range (k + 2)) (fun j => nestG p.length K j _ _)]
        exact Finset.sum_le_sum fun j _ => ih _ (by omega) _ _
    · simp [hlt]

end NestCert

/-! ### The kernel's count with separate slot bounds -/

namespace SlotCert

/-- Rows `n, n - 1, …, 0` of the count of layouts, by dynamic programming with structural
recursion (so the kernel can evaluate it): the `x` piece of length `1..Mx`, the `u` slot at most
`Mu`, the `y` slot at most `My` (a nested `y` is long, the pieces are short). -/
def slotTable (P Mx Mu My : ℕ) (K : SlotCounts) : ℕ → List (List ℕ)
  | 0 => [List.replicate P 0]
  | n + 1 =>
    let T := slotTable P Mx Mu My K n
    ((List.range P).map fun h =>
      ((List.range Mx).map fun i =>
        if i + 1 ≤ n + 1 then K.base h (i + 1) (n + 1 - (i + 1)) else 0).sum +
      ((List.range Mx).map fun i => ((List.range (Mu + 1)).map fun Lu =>
        ((List.range (My + 1)).map fun Ly =>
          if i + 1 + Lu + Ly < n + 1 then
            K.w h (i + 1) ((h + (n + 1 - (Lu + Ly))) % P) Lu *
              K.yc ((h + (n + 1 - Ly)) % P) Ly *
              (T.getD (n - (n + 1 - (i + 1 + Lu + Ly))) []).getD ((h + (i + 1)) % P) 0
          else 0).sum).sum).sum) :: T

/-- The computable count of layouts of `n` digits from phase `h`. -/
def dpCount (P Mx Mu My : ℕ) (K : SlotCounts) (h n : ℕ) : ℕ := ((slotTable P Mx Mu My K n).headD []).getD h 0

theorem slotTable_getD (P Mx Mu My : ℕ) (K : SlotCounts) :
    ∀ n i, i ≤ n → (slotTable P Mx Mu My K n).getD i [] = (slotTable P Mx Mu My K (n - i)).headD []
  | 0, 0, _ => by simp [slotTable]
  | n + 1, 0, _ => by simp [slotTable]
  | n + 1, i + 1, h => by
    rw [Nat.add_sub_add_right, ← slotTable_getD P Mx Mu My K n i (by omega), slotTable.eq_2]
    simp


/-- The recursion behind `dpCount`. -/
theorem dpCount_succ {P : ℕ} (Mx Mu My : ℕ) (K : SlotCounts) {h : ℕ} (hh : h < P) (n : ℕ) :
    dpCount P Mx Mu My K h (n + 1) =
      (∑ i ∈ Finset.range Mx, if i + 1 ≤ n + 1 then K.base h (i + 1) (n + 1 - (i + 1)) else 0) +
      ∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1), ∑ Ly ∈ Finset.range (My + 1),
        if i + 1 + Lu + Ly < n + 1 then
          K.w h (i + 1) ((h + (n + 1 - (Lu + Ly))) % P) Lu *
            K.yc ((h + (n + 1 - Ly)) % P) Ly *
            dpCount P Mx Mu My K ((h + (i + 1)) % P) (n + 1 - (i + 1 + Lu + Ly))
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
  · rw [dpCount, ← List.getD_eq_getElem?_getD (l := slotTable P Mx Mu My K n),
      slotTable_getD P Mx Mu My K n _ (by omega),
      show n - (n - (n + 1 - (i + 1 + Lu + Ly))) = n + 1 - (i + 1 + Lu + Ly) by omega]
    simp only [List.getD_eq_getElem?_getD]
  · rfl

theorem dpCount_zero (P Mx Mu My : ℕ) (K : SlotCounts) (h : ℕ) : dpCount P Mx Mu My K h 0 = 0 := by
  simp [dpCount, slotTable, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl


/-- The computable count is at most the full count (it uses only some of the slots). -/
theorem dpCount_le_slotCount {P : ℕ} (Mx Mu My : ℕ) (K : SlotCounts) (n : ℕ) :
    ∀ h, h < P → dpCount P Mx Mu My K h n ≤ slotCount P K h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h hh
  rcases n with _ | n
  · rw [dpCount_zero]; exact Nat.zero_le _
  rw [dpCount_succ Mx Mu My K hh, slotCount]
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



/-- **Growth at every length.** If a positive vector `v` (indexed by start and end phase) passes
the one-level check at `1/μ` (`hstep`: the paper's operator, applied to `v`, is at least `v`),
and the count is at least `C₀ μ^n v` on a window of `3M + 1` lengths, then it is at least
`C₀ μ^n v` at every length from the window on. -/
theorem dpCount_growth {P Mx Mu My : ℕ} (hP : 0 < P) (K : SlotCounts) (μ C₀ : ℚ) (v : ℕ → ℕ → ℚ)
    (n₀ : ℕ) (hμ : 0 < μ) (hC₀ : 0 ≤ C₀)
    (hstep : ∀ h < P, ∀ e < P, v h e ≤
      ∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1), ∑ Ly ∈ Finset.range (My + 1),
        (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          μ ^ (i + 1 + Lu + Ly) * v ((h + (i + 1)) % P) (subMod P e (Lu + Ly)))
    (hwin : ∀ n, n₀ ≤ n → n ≤ n₀ + (Mx + Mu + My) → ∀ h < P,
      C₀ * μ ^ n * v h ((h + n) % P) ≤ dpCount P Mx Mu My K h n) :
    ∀ n, n₀ ≤ n → ∀ h < P, C₀ * μ ^ n * v h ((h + n) % P) ≤ dpCount P Mx Mu My K h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h hh
  by_cases hsmall : n ≤ n₀ + (Mx + Mu + My)
  · exact hwin n hn hsmall h hh
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set e := (h + (n' + 1)) % P with he
  have heP : e < P := Nat.mod_lt _ hP
  rw [dpCount_succ Mx Mu My K hh]
  push_cast
  -- each step term is at least C₀ μ^n (its share of the check)
  have hterm : ∀ i ∈ Finset.range Mx, ∀ Lu ∈ Finset.range (Mu + 1), ∀ Ly ∈ Finset.range (My + 1),
      C₀ * μ ^ (n' + 1) * ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) *
        (K.yc (subMod P e Ly) Ly : ℚ) / μ ^ (i + 1 + Lu + Ly) *
          v ((h + (i + 1)) % P) (subMod P e (Lu + Ly))) ≤
      (if i + 1 + Lu + Ly < n' + 1 then
        (K.w h (i + 1) ((h + (n' + 1 - (Lu + Ly))) % P) Lu : ℚ) *
          (K.yc ((h + (n' + 1 - Ly)) % P) Ly : ℚ) *
          (dpCount P Mx Mu My K ((h + (i + 1)) % P) (n' + 1 - (i + 1 + Lu + Ly)) : ℚ)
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
            (dpCount P Mx Mu My K ((h + (i + 1)) % P) m : ℚ) :=
          mul_le_mul_of_nonneg_left hih hw0

  have hpos : (0 : ℚ) ≤ C₀ * μ ^ (n' + 1) := by positivity
  calc C₀ * μ ^ (n' + 1) * v h e
      ≤ C₀ * μ ^ (n' + 1) * ∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1),
          ∑ Ly ∈ Finset.range (My + 1),
          (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
            μ ^ (i + 1 + Lu + Ly) * v ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) :=
        mul_le_mul_of_nonneg_left (hstep h hh e heP) hpos
    _ ≤ ∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1), ∑ Ly ∈ Finset.range (My + 1),
          (if i + 1 + Lu + Ly < n' + 1 then
            (K.w h (i + 1) ((h + (n' + 1 - (Lu + Ly))) % P) Lu : ℚ) *
              (K.yc ((h + (n' + 1 - Ly)) % P) Ly : ℚ) *
              (dpCount P Mx Mu My K ((h + (i + 1)) % P) (n' + 1 - (i + 1 + Lu + Ly)) : ℚ)
          else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun Lu hLu =>
          Finset.sum_le_sum fun Ly hLy => hterm i hi Lu hLu Ly hLy
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)

end SlotCert

/-! ### Every level above `Ls` at once: a renewal count -/

/-- The counts of a renewal family: values of every level above `Ls`, built on level `Ls + 1`,
with `Y` nested from the levels up to `Ls` only. `T` is a table of lower bounds for the level
counts (`T ≤ nestG`, checked by the kernel). In the form `slotCount` takes, so the growth lemma
`dpCount_growth` applies as it is. -/
def renewK (Ls : ℕ) (K : NestCounts) (T : ℕ → ℕ → ℕ → ℕ) : SlotCounts where
  base h L1 L := if L1 = 1 then T (Ls + 1) h (L + 1) else 0
  w := K.w
  yc g Ly := if Ly = 0 then 1 else K.yc g Ly + 2 * ∑ j ∈ Finset.range (Ls + 1), T j g Ly


/-- The count is monotone in its coefficients. -/
theorem slotCount_mono (P : ℕ) {K K' : SlotCounts} (hb : ∀ h L1 L, K.base h L1 L ≤ K'.base h L1 L)
    (hw : ∀ h L1 g Lu, K.w h L1 g Lu ≤ K'.w h L1 g Lu) (hy : ∀ g Ly, K.yc g Ly ≤ K'.yc g Ly)
    (n : ℕ) : ∀ h, slotCount P K h n ≤ slotCount P K' h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h
  rw [slotCount, slotCount]
  apply add_le_add (Finset.sum_le_sum fun i _ => hb _ _ _)
  apply Finset.sum_le_sum
  intro t _
  split_ifs with hlt
  · exact Nat.mul_le_mul (Nat.mul_le_mul (hw _ _ _ _) (hy _ _)) (ih _ (by omega) _)
  · exact le_rfl

/-- The sum of the level counts from level `Ls + 1` to `Ls + N`. -/
def nestS (P Ls : ℕ) (K : NestCounts) (N h n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range N, nestG P K (Ls + 1 + d) h n

theorem nestS_mono (P Ls : ℕ) (K : NestCounts) {N N' : ℕ} (hN : N ≤ N') (h n : ℕ) :
    nestS P Ls K N h n ≤ nestS P Ls K N' h n :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hN))
    (fun _ _ _ => Nat.zero_le _)

/-- One level up, summed over the steps: the renewal coefficients are at most the level ones. -/
theorem renew_step (P Ls : ℕ) (K : NestCounts) (T : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ ℓ h n, T ℓ h n ≤ nestG P K ℓ h n) (d h n : ℕ) :
    ∑ t ∈ Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n),
      (if t.1 + 1 + t.2.1 + t.2.2 < n then
        K.w h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % P) t.2.1 *
          (renewK Ls K T).yc ((h + (n - t.2.2)) % P) t.2.2 *
          nestG P K (Ls + 1 + d) ((h + (t.1 + 1)) % P) (n - (t.1 + 1 + t.2.1 + t.2.2))
      else 0) ≤ nestG P K (Ls + 1 + d + 1) h n := by
  rw [show Ls + 1 + d + 1 = (Ls + d) + 2 by omega, nestG]
  apply Finset.sum_le_sum
  intro t _
  by_cases hlt : t.1 + 1 + t.2.1 + t.2.2 < n
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    rw [show Ls + 1 + d = Ls + d + 1 by omega, mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm]
    apply Nat.mul_le_mul_left
    simp only [renewK]
    by_cases h0 : t.2.2 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      rw [Finset.sum_attach (Finset.range (Ls + d + 2)) (fun j => nestG P K j _ _)]
      calc ∑ j ∈ Finset.range (Ls + 1), T j _ _
          ≤ ∑ j ∈ Finset.range (Ls + 1), nestG P K j _ _ := Finset.sum_le_sum fun j _ => hT _ _ _
        _ ≤ ∑ j ∈ Finset.range (Ls + d + 2), nestG P K j _ _ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun _ _ _ => Nat.zero_le _)
  · simp [hlt]

/-- **The renewal count is at most the sum of the level counts** from `Ls + 1` on. -/
theorem slotCount_renew_le (P Ls : ℕ) (K : NestCounts) (T : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ ℓ h n, T ℓ h n ≤ nestG P K ℓ h n) (n : ℕ) :
    ∀ h, slotCount P (renewK Ls K T) h n ≤ nestS P Ls K (n + 1) h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h
  have hS : nestS P Ls K (n + 1) h n =
      nestG P K (Ls + 1) h n + ∑ d ∈ Finset.range n, nestG P K (Ls + 1 + (d + 1)) h n := by
    rw [nestS, Finset.sum_range_succ', add_comm, Nat.add_zero]
  rw [slotCount, hS]
  apply add_le_add
  · -- level Ls + 1: the base
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ']
      have hrest : ∑ i ∈ Finset.range n, (renewK Ls K T).base h (i + 1 + 1) (n + 1 - (i + 1 + 1))
          = 0 := Finset.sum_eq_zero fun i _ => by simp [renewK]
      rw [hrest, zero_add]
      simp only [renewK, ↓reduceIte, Nat.zero_add]
      rw [show n + 1 - 1 + 1 = n + 1 by omega]
      exact hT _ _ _
  · -- the steps: each sub-count is at most the level sums, then one level up
    calc ∑ t ∈ Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n),
          (if _hlt : t.1 + 1 + t.2.1 + t.2.2 < n then
            (renewK Ls K T).w h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % P) t.2.1 *
              (renewK Ls K T).yc ((h + (n - t.2.2)) % P) t.2.2 *
              slotCount P (renewK Ls K T) ((h + (t.1 + 1)) % P) (n - (t.1 + 1 + t.2.1 + t.2.2))
          else 0)
        ≤ ∑ t ∈ Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n),
          (if t.1 + 1 + t.2.1 + t.2.2 < n then
            K.w h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % P) t.2.1 *
              (renewK Ls K T).yc ((h + (n - t.2.2)) % P) t.2.2 *
              ∑ d ∈ Finset.range n,
                nestG P K (Ls + 1 + d) ((h + (t.1 + 1)) % P) (n - (t.1 + 1 + t.2.1 + t.2.2))
          else 0) := by
          apply Finset.sum_le_sum
          intro t _
          by_cases hlt : t.1 + 1 + t.2.1 + t.2.2 < n
          · simp only [hlt, ↓reduceIte, ↓reduceDIte]
            apply Nat.mul_le_mul_left
            refine le_trans (ih _ (by omega) _) ?_
            exact nestS_mono P Ls K (by omega) _ _
          · simp [hlt]
      _ = ∑ d ∈ Finset.range n, ∑ t ∈ Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n),
          (if t.1 + 1 + t.2.1 + t.2.2 < n then
            K.w h (t.1 + 1) ((h + (n - (t.2.1 + t.2.2))) % P) t.2.1 *
              (renewK Ls K T).yc ((h + (n - t.2.2)) % P) t.2.2 *
              nestG P K (Ls + 1 + d) ((h + (t.1 + 1)) % P) (n - (t.1 + 1 + t.2.1 + t.2.2))
          else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          split_ifs
          · rw [Finset.mul_sum]
          · simp
      _ ≤ ∑ d ∈ Finset.range n, nestG P K (Ls + 1 + (d + 1)) h n := by
          apply Finset.sum_le_sum
          intro d _
          exact renew_step P Ls K T hT d h n

namespace NestCert

variable {b : ℕ} {p : List ℕ} {C : NestCert b p}

/-- The values of every level from `Ls + 1` to `Ls + N`, of `n` digits from phase `h`. -/
def highVals (C : NestCert b p) (Ls N h n : ℕ) : Finset ℕ :=
  (Finset.range N).biUnion fun d => C.lv (Ls + 1 + d) h n

/-- **They number at least the sum of the level counts.** -/
theorem nestS_le_card (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin) (K : NestCounts)
    (hbase : ∀ h L1 L, K.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % p.length) L).card)
    (hw : ∀ h L1 g Lu, K.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
    (hy : ∀ g Ly, K.yc g Ly ≤ (C.Y g Ly).card) (Ls N h n : ℕ) :
    nestS p.length Ls K N h n ≤ (C.highVals Ls N h n).card := by
  rw [highVals, Finset.card_biUnion]
  · exact Finset.sum_le_sum fun d _ => nestG_le_card hL D K hbase hw hy n _ h
  · intro d _ d' _ hdd
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    exact hdd (by have := (C.lv_unique hL D n _ _ h n v hv hv').1; omega)

/-- Every such value is made by the `n` digits from phase `h`. -/
theorem highVals_makes (hL : C.LevelsOk) {Ls N h n v : ℕ} (hv : v ∈ C.highVals Ls N h n) :
    Makes b (piece p h n) v ∧ 2 ^ C.zmin ≤ v := by
  simp only [highVals, Finset.mem_biUnion] at hv
  obtain ⟨d, -, hv⟩ := hv
  exact ⟨(C.lv_spec hL n _ h v hv).2.1, C.two_pow_le_of_mem_lv hL hv⟩

end NestCert

/-! ### A table of level counts, checked one entry at a time -/

/-- The `y` options of level `k + 2` on a table `T`: piece values, and twice the layouts of the
levels up to `k + 1` (both signs). -/
def ySum (K : NestCounts) (T : ℕ → ℕ → ℕ → ℕ) (k g Ly : ℕ) : ℕ :=
  K.yc g Ly + 2 * ((List.range (k + 2)).map fun j => T j g Ly).sum

/-- One step of the level recursion, evaluated on a table `T` instead of `nestG` (list sums, so
the kernel can compute it): the `x` piece is shorter than `Mx + 1`, the `u` slot at most `Mu`,
and the `y` options of level `k + 2` read from `Yf k` (`ySum K T` exactly, or a checked table of
lower bounds, which saves the kernel the inner sum in every term). -/
def locB (P Mx Mu : ℕ) (K : NestCounts) (T Yf : ℕ → ℕ → ℕ → ℕ) (ℓ h n : ℕ) : ℕ :=
  match ℓ with
  | 0 => 0
  | 1 => ((List.range n).map fun i => K.base h (i + 1) (n - (i + 1))).sum
  | k + 2 =>
    ((List.range Mx).map fun i => ((List.range (Mu + 1)).map fun Lu =>
      ((List.range n).map fun Ly =>
        if i + 1 + Lu + Ly < n then
          K.w h (i + 1) ((h + (n - (Lu + Ly))) % P) Lu *
            (T (k + 1) ((h + (i + 1)) % P) (n - (i + 1 + Lu + Ly)) *
              (if Ly = 0 then 1 else Yf k ((h + (n - Ly)) % P) Ly))
        else 0).sum).sum).sum

/-- With `y` options below others, the step is below. -/
theorem locB_mono_y (P Mx Mu : ℕ) (K : NestCounts) (T : ℕ → ℕ → ℕ → ℕ) {Yf Yf' : ℕ → ℕ → ℕ → ℕ}
    (hY : ∀ k g Ly, Yf k g Ly ≤ Yf' k g Ly) (ℓ h n : ℕ) :
    locB P Mx Mu K T Yf ℓ h n ≤ locB P Mx Mu K T Yf' ℓ h n := by
  rcases ℓ with _ | _ | k
  · exact le_rfl
  · exact le_rfl
  · simp only [locB]
    apply List.sum_le_sum; intro i _
    apply List.sum_le_sum; intro Lu _
    apply List.sum_le_sum; intro Ly _
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hY _ _ _))
    · exact le_rfl

/-- **A checked table is a lower bound for the level counts.** If every entry is at most one step
of the recursion on the table itself (`hloc`), then `T ≤ nestG` everywhere (the bounded step only
drops terms). -/
theorem table_le_nestG (P Mx Mu : ℕ) (K : NestCounts) (T : ℕ → ℕ → ℕ → ℕ)
    (hloc : ∀ ℓ h n, T ℓ h n ≤ locB P Mx Mu K T (ySum K T) ℓ h n) (n : ℕ) :
    ∀ ℓ h, T ℓ h n ≤ nestG P K ℓ h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ℓ h
  refine le_trans (hloc ℓ h n) ?_
  rcases ℓ with _ | _ | k
  · simp [locB, nestG]
  · rw [locB, nestG, SlotCert.sum_range_list]
  · rw [locB, nestG]
    simp only [dite_eq_ite, Finset.sum_product]
    rw [SlotCert.sum_range_list]
    apply SlotCert.sum_range_le_sum_range
    · intro i hiM hin
      rw [SlotCert.sum_range_list]
      apply SlotCert.sum_range_le_sum_range
      · intro Lu hLuM hLun
        rw [SlotCert.sum_range_list]
        apply Finset.sum_le_sum
        intro Ly hLy
        by_cases hlt : i + 1 + Lu + Ly < n
        · simp only [hlt, ↓reduceIte]
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul (ih _ (by omega) _ _)
          by_cases h0 : Ly = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte, ySum]
            apply Nat.add_le_add_left
            apply Nat.mul_le_mul_left
            rw [SlotCert.sum_range_list,
              Finset.sum_attach (Finset.range (k + 2)) (fun j => nestG P K j _ _)]
            exact Finset.sum_le_sum fun j _ =>
              ih Ly (by simp only [Finset.mem_range] at hLy; omega) _ _
        · simp [hlt]
      · intro Lu _ hLun
        rw [SlotCert.sum_range_list]
        apply Finset.sum_eq_zero
        intro Ly _
        simp only [ite_eq_right_iff]
        intro hc; omega
    · intro i _ hin
      rw [SlotCert.sum_range_list]
      apply Finset.sum_eq_zero; intro Lu _
      rw [SlotCert.sum_range_list]
      apply Finset.sum_eq_zero; intro Ly _
      simp only [ite_eq_right_iff]
      intro hc; omega

namespace NestCert

variable {b : ℕ} {p : List ℕ} {C : NestCert b p}

/-- **Growth at every length for nested certificates.** With a checked table `T` of level counts,
the renewal family of every level above `Ls` (`Y` nested from the levels up to `Ls`), with any
coefficients `K''` below its own (precomputed sums are cheaper for the kernel), passes the
one-level check `hstep` at `1/μ` with a positive vector `v` and has a layout in a window of lengths
(`hwin`); then the `n` digits from phase `h` make at least `C₀ μ^n v` distinct values of those
levels, for every `n ≥ n₀`. -/
theorem nest_growth (hL : C.LevelsOk) (D : NestDecoder C.B C.zmin) (K : NestCounts)
    (hbase : ∀ h L1 L, K.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % p.length) L).card)
    (hw : ∀ h L1 g Lu, K.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
    (hy : ∀ g Ly, K.yc g Ly ≤ (C.Y g Ly).card)
    (Ls Mx Mu : ℕ) (T : ℕ → ℕ → ℕ → ℕ)
    (hloc : ∀ ℓ h n, T ℓ h n ≤ locB p.length Mx Mu K T (ySum K T) ℓ h n)
    (K'' : SlotCounts) (hKb : ∀ h L1 L, K''.base h L1 L ≤ (renewK Ls K T).base h L1 L)
    (hKw : ∀ h L1 g Lu, K''.w h L1 g Lu ≤ (renewK Ls K T).w h L1 g Lu)
    (hKy : ∀ g Ly, K''.yc g Ly ≤ (renewK Ls K T).yc g Ly)
    {Mx' Mu' My : ℕ} (hP : 0 < p.length) (μ C₀ : ℚ) (v : ℕ → ℕ → ℚ) (n₀ : ℕ) (hμ : 0 < μ) (hC₀ : 0 ≤ C₀)
    (hstep : ∀ h < p.length, ∀ e < p.length, v h e ≤
      ∑ i ∈ Finset.range Mx', ∑ Lu ∈ Finset.range (Mu' + 1), ∑ Ly ∈ Finset.range (My + 1),
        (K''.w h (i + 1) (SlotCert.subMod p.length e (Lu + Ly)) Lu : ℚ) *
          (K''.yc (SlotCert.subMod p.length e Ly) Ly : ℚ) /
          μ ^ (i + 1 + Lu + Ly) * v ((h + (i + 1)) % p.length) (SlotCert.subMod p.length e (Lu + Ly)))
    (hwin : ∀ n, n₀ ≤ n → n ≤ n₀ + (Mx' + Mu' + My) → ∀ h < p.length,
      C₀ * μ ^ n * v h ((h + n) % p.length) ≤
        SlotCert.dpCount p.length Mx' Mu' My K'' h n) :
    ∀ n, n₀ ≤ n → ∀ h < p.length,
      C₀ * μ ^ n * v h ((h + n) % p.length) ≤ (C.highVals Ls (n + 1) h n).card := by
  intro n hn h hh
  have h1 := SlotCert.dpCount_growth hP K'' μ C₀ v n₀ hμ hC₀ hstep hwin n hn h hh
  have h2 := (SlotCert.dpCount_le_slotCount Mx' Mu' My K'' n h hh).trans
    (slotCount_mono p.length hKb hKw hKy n h)
  have h3 := slotCount_renew_le p.length Ls K T
    (fun ℓ h n => table_le_nestG p.length Mx Mu K T hloc n ℓ h) n h
  have h4 := nestS_le_card hL D K hbase hw hy Ls (n + 1) h n
  calc C₀ * μ ^ n * v h ((h + n) % p.length)
      ≤ (SlotCert.dpCount p.length Mx' Mu' My K'' h n : ℚ) := h1
    _ ≤ ((C.highVals Ls (n + 1) h n).card : ℚ) := by exact_mod_cast h2.trans (h3.trans h4)

end NestCert

/-! ### Decoders from Matveev's theorem -/

set_option maxRecDepth 20000 in
/-- Matveev's theorem decodes 64-bit values with level-1 exponents from 73 and a `y` up to half
the exponent: the threshold is `4 (3 + 2^56 · 67) + 1 < 2^73`. -/
noncomputable def nestDecoder64 (hM : MatveevRational) : NestCert.NestDecoder 64 73 where
  f := matveevF 64
  hf := linFormBound_of_matveev hM (by norm_num)
  hfa := matveevF_antitone (by norm_num)
  Eth := 4 * (3 + 2 ^ 56 * (8 + 59)) + 1
  hthr := by
    intro T E hT hE
    have h1 : 1 ≤ 64 := by norm_num
    have ha : 2 * 64 + 3 ≤ 2 ^ 8 := by norm_num
    have hk : 8 * 2 ^ 56 ≤ 2 ^ 59 := by norm_num
    exact matveev_threshold h1 matveevK_64 ha hk hT (by omega)
  hz := by norm_num
  hzB := by norm_num

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 8192 in
/-- Matveev's theorem decodes 4096-bit values with level-1 exponents from 4097 and a `y` up to
half the exponent: the threshold is `4 (3 + 2^74 · 91) + 1`, far below `2^4097`. -/
noncomputable def nestDecoder4096 (hM : MatveevRational) : NestCert.NestDecoder 4096 4097 where
  f := matveevF 4096
  hf := linFormBound_of_matveev hM (by norm_num)
  hfa := matveevF_antitone (by norm_num)
  Eth := 4 * (3 + 2 ^ 74 * (14 + 77)) + 1
  hthr := by
    intro T E hT hE
    have h1 : 1 ≤ 4096 := by norm_num
    have ha : 2 * 4096 + 3 ≤ 2 ^ 14 := by norm_num
    have hk : 8 * 2 ^ 74 ≤ 2 ^ 77 := by norm_num
    exact matveev_threshold h1 matveevK_4096 ha hk hT (by omega)
  hz := by norm_num
  hzB := by norm_num

namespace NestCert

variable {b : ℕ} {p : List ℕ} {C : NestCert b p}

/-- Values below `2^64`, level-1 exponents in `[73, 2^64)`: the levels are separated (bases 6
to 8). -/
theorem levelsOk_64 (hB : C.B = 64) (hBz : C.Bz = 64) (hz : C.zmin = 73) : C.LevelsOk where
  hB := by rw [hB]; norm_num
  h1 := by rw [hB, hBz, hz]; norm_num
  hz := by rw [hB, hz]; norm_num
  hBz := by rw [hB, hz]; norm_num

/-- The 64-bit decoder, for a certificate with those bounds. -/
noncomputable def decoder64 (hM : MatveevRational) (hB : C.B = 64) (hz : C.zmin = 73) :
    NestDecoder C.B C.zmin := by
  rw [hB, hz]; exact nestDecoder64 hM

end NestCert

end OrderlyFriedman
