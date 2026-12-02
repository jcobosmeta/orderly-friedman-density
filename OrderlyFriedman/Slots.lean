/-
# Slot certificates and counts of layouts

What the slot encodings of bases 6 to 9 share at the bottom:

* `SlotCert`: for each phase `h` and length `L`, the values of the piece of phase `h` and length
  `L` used as `x`, `u`, `y` and `z` (bases 6 and 7 build one from checked witnesses,
  `SlotCheck.lean`, and turn it into a nested certificate, `SlotCert.toNest`), with `pairs`, the
  pairs `(x, U)` with `U < x`;
* `SlotCounts` and `slotCount`: plain numbers behind a count of layouts, and the count they give
  (the nested encoding, `NestSlots.lean`, bounds its values by it);
* small helpers: list sums as `Finset` sums, `subMod`, and lookups in nested lists (`get2` to
  `get4`) for tables the kernel reads.
-/
import OrderlyFriedman.Decoding

namespace OrderlyFriedman

/-- A certificate for the slot encoding: for each phase `h` and length `L`, the values of the
piece of phase `h` and length `L` used as `x`, `u`, `y` and `z`, with what the encoding needs of
them. All values are below `2^B`; level-1 exponents are at least `zmin`. -/
structure SlotCert (b : ℕ) (p : List ℕ) where
  B : ℕ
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

namespace SlotCert

variable {b : ℕ} {p : List ℕ} (C : SlotCert b p)

/-- The choices for the `u` slot: absent (`U = 1`) or a value of the piece of length `Lu`. -/
def uOpts (g Lu : ℕ) : Finset ℕ := if Lu = 0 then {1} else C.U g Lu

/-- The choices for the `y` slot: absent (`Y = 0`) or a value of the piece of length `Ly`. -/
def yOpts (g Ly : ℕ) : Finset ℤ := if Ly = 0 then {0} else C.Y g Ly

/-- The pairs `(x, U)` of an `x` piece of phase `h` and length `L1` and a `u` slot of length `Lu`
at phase `g` (`Lu = 0`: no `u`, `U = 1`), with `U < x`. -/
def pairs (h L1 g Lu : ℕ) : Finset (ℕ × ℕ) :=
  (C.X h L1 ×ˢ C.uOpts g Lu).filter fun q => q.2 < q.1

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

theorem sum_range_list (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := list_sum_range f m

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

/-- `(a - c) mod P` for `a < P`, without underflow: `(a + P c - c) mod P`. -/
def subMod (P a c : ℕ) : ℕ := (a + P * c - c) % P

theorem subMod_eq {P a c : ℕ} (hP : 0 < P) (hc : c ≤ a) : (a - c) % P = subMod P (a % P) c := by
  unfold subMod
  have hcP : c ≤ P * c := Nat.le_mul_of_pos_left c hP
  have h1 : (a - c) + P * c = (a % P + P * c - c) + P * (a / P) := by
    have := Nat.mod_add_div a P
    omega
  rw [← Nat.add_mul_mod_self_left (a - c) P c, h1, Nat.add_mul_mod_self_left]

end SlotCert

/-! ### Lookups in tables -/

def get2 (t : List (List ℕ)) (i j : ℕ) : ℕ := (t.getD i []).getD j 0
def get3 (t : List (List (List ℕ))) (i j k : ℕ) : ℕ := ((t.getD i []).getD j []).getD k 0
def get4 (t : List (List (List (List ℕ)))) (i j k l : ℕ) : ℕ :=
  (((t.getD i []).getD j []).getD k []).getD l 0

end OrderlyFriedman
