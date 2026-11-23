/-
# Checking a slot certificate

A slot certificate (`Slots.lean`) is built here from data the kernel can check:

* per phase, a list of witnesses `⟨L, v, e, isX⟩`, sorted by `v`: the piece of phase `h` and
  length `L` makes the positive integer `v` by the expression `e`, and `v < 2^64`; `isX` marks the
  values usable as `x` (`v ≥ 2` and not a perfect power, checked). The slot sets are filters of
  it: `x` the marked values, `u` the values `≥ 2`, `y` the values with both signs (unary minus),
  `z` the values `≥ zmin`. Sorted lists make every value belong to one length only.
* tables of counts (`SlotCounts.ofTables`), each entry checked against the lists: level-1 pairs
  `x^z`, pairs `(x, u)` with `u < x` (counted by one merge of the two sorted lists, `mergeCount`),
  and the choices for `y`.
* a positive vector `v` and a rate `μ = mn / md` for `dpCount_growth`, with the one-level check
  done in natural numbers (`stepOk`, everything multiplied by `mn^(3M)`), and a window of `3M + 1`
  lengths where every phase has at least one layout.

`growth_of_checks` puts it together: the values of `n` digits number at least `C₀ μ^n v`.
-/
import PtpLean.Cert
import PtpLean.Slots
import Mathlib.Algebra.BigOperators.Field

namespace PtpLean
open Expr SlotCert

/-! ### Witnesses -/

/-- The piece of length `L` makes the positive integer `v` by `e`; `isX`: `v` serves as an `x`. -/
structure SWit where
  L : ℕ
  v : ℕ
  e : Expr
  isX : Bool

/-- One witness of phase `h` checks out. -/
def SWit.ok (b : ℕ) (p : List ℕ) (h : ℕ) (w : SWit) : Bool :=
  (w.e.digits == piece p h w.L) && evalIs b w.e w.v && decide (1 ≤ w.v) &&
    decide (w.v < 2 ^ 64) && (!w.isX || (decide (2 ≤ w.v) && notPow w.v))

theorem SWit.ok_spec {b : ℕ} {p : List ℕ} {h : ℕ} {w : SWit} (hw : w.ok b p h = true) :
    Makes b (piece p h w.L) w.v ∧ 1 ≤ w.v ∧ w.v < 2 ^ 64 ∧
      (w.isX = true → 2 ≤ w.v ∧ ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ w.v) := by
  simp only [SWit.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hw
  obtain ⟨⟨⟨⟨hd, he⟩, h1⟩, h64⟩, hx⟩ := hw
  refine ⟨⟨w.e, hd, evalIs_spec he⟩, h1, h64, fun hX => ?_⟩
  rcases hx with hx | ⟨h2, hnp⟩
  · rw [hX] at hx; exact absurd hx (by decide)
  · exact ⟨h2, notPow_spec hnp h2⟩

/-- The values of length `L` among the witnesses `ws` that pass `q`. -/
def sel (ws : List SWit) (L : ℕ) (q : SWit → Bool) : List ℕ :=
  (ws.filter fun w => w.L == L && q w).map (·.v)

theorem mem_sel {ws : List SWit} {L : ℕ} {q : SWit → Bool} {v : ℕ} :
    v ∈ sel ws L q ↔ ∃ w ∈ ws, w.L = L ∧ q w = true ∧ w.v = v := by
  simp [sel, and_assoc]

theorem sel_pairwise {ws : List SWit} (hs : strictInc (ws.map (·.v)) = true) (L : ℕ)
    (q : SWit → Bool) : (sel ws L q).Pairwise (· < ·) :=
  (strictInc_pairwise hs).sublist ((List.filter_sublist).map _)

theorem sel_nodup {ws : List SWit} (hs : strictInc (ws.map (·.v)) = true) (L : ℕ)
    (q : SWit → Bool) : (sel ws L q).Nodup :=
  (sel_pairwise hs L q).imp (fun hlt => ne_of_lt hlt)

/-- A value belongs to one length only. -/
theorem sel_disj {ws : List SWit} (hs : strictInc (ws.map (·.v)) = true) {L L' : ℕ}
    {q q' : SWit → Bool} {v : ℕ} (h1 : v ∈ sel ws L q) (h2 : v ∈ sel ws L' q') : L = L' := by
  obtain ⟨w, hw, hL, -, hv⟩ := mem_sel.mp h1
  obtain ⟨w', hw', hL', -, hv'⟩ := mem_sel.mp h2
  have hnd : (ws.map (·.v)).Nodup := (strictInc_pairwise hs).imp (fun hlt => ne_of_lt hlt)
  have := List.inj_on_of_nodup_map hnd hw hw' (hv.trans hv'.symm)
  rw [← hL, ← hL', this]

/-- The filters behind the slot sets. -/
def qX : SWit → Bool := (·.isX)
def qU : SWit → Bool := fun w => decide (2 ≤ w.v)
def qY : SWit → Bool := fun _ => true
def qZ (zmin : ℕ) : SWit → Bool := fun w => decide (zmin ≤ w.v)

/-- The `u` slot as a list: absent (`[1]`) or the values `≥ 2`. -/
def uList (ws : List SWit) (Lu : ℕ) : List ℕ := if Lu = 0 then [1] else sel ws Lu qU

section ofWitnesses

variable {b : ℕ} {p : List ℕ} {W : ℕ → List SWit}

theorem wit_of_mem (hok : ∀ h, (W h).all (SWit.ok b p h) = true) {h L : ℕ} {q : SWit → Bool}
    {v : ℕ} (hv : v ∈ sel (W h) L q) :
    ∃ w ∈ W h, w.L = L ∧ q w = true ∧ w.v = v ∧ Makes b (piece p h L) v ∧ 1 ≤ v ∧ v < 2 ^ 64 ∧
      (w.isX = true → 2 ≤ v ∧ ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ v) := by
  obtain ⟨w, hw, hL, hq, rfl⟩ := mem_sel.mp hv
  have := SWit.ok_spec (List.all_eq_true.mp (hok h) w hw)
  rw [hL] at this
  exact ⟨w, hw, hL, hq, rfl, this⟩

/-- The `y` values of a piece: `v` and `-v` for each of its values. -/
def yFin (ws : List SWit) (L : ℕ) : Finset ℤ :=
  ((sel ws L qY).map fun v : ℕ => (v : ℤ)).toFinset ∪
    ((sel ws L qY).map fun v : ℕ => -(v : ℤ)).toFinset

theorem mem_yFin {ws : List SWit} {L : ℕ} {y : ℤ} :
    y ∈ yFin ws L ↔ ∃ v ∈ sel ws L qY, y = v ∨ y = -(v : ℤ) := by
  simp only [yFin, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩
  · rintro ⟨v, hv, rfl | rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

/-- **Checked witnesses give a slot certificate** (values below `2^64`). -/
def SlotCert.ofWitnesses (b : ℕ) (p : List ℕ) (W : ℕ → List SWit) (zmin : ℕ)
    (hok : ∀ h, (W h).all (SWit.ok b p h) = true)
    (hs : ∀ h, strictInc ((W h).map (·.v)) = true) : SlotCert b p where
  B := 64
  M := 0
  zmin := zmin
  X h L := (sel (W h) L qX).toFinset
  U h L := (sel (W h) L qU).toFinset
  Y h L := yFin (W h) L
  Z h L := (sel (W h) L (qZ zmin)).toFinset
  x_makes h L x hx := by
    obtain ⟨w, -, -, -, -, hm, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hx); exact hm
  x_two h L x hx := by
    obtain ⟨w, -, -, hq, rfl, -, -, -, hX⟩ := wit_of_mem hok (List.mem_toFinset.mp hx)
    exact (hX hq).1
  x_lt h L x hx := by
    obtain ⟨w, -, -, -, -, -, -, h64, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hx)
    exact h64
  x_notpow h L x hx := by
    obtain ⟨w, -, -, hq, rfl, -, -, -, hX⟩ := wit_of_mem hok (List.mem_toFinset.mp hx)
    exact (hX hq).2
  x_disj h L L' x hx hx' := sel_disj (hs h) (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx')
  u_makes h L u hu := by
    obtain ⟨w, -, -, -, -, hm, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hu); exact hm
  u_two h L u hu := by
    obtain ⟨w, -, -, hq, rfl, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hu)
    exact of_decide_eq_true hq
  u_disj h L L' u hu hu' := sel_disj (hs h) (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hu')
  y_makes h L y hy := by
    obtain ⟨v, hv, rfl | rfl⟩ := mem_yFin.mp hy
    · obtain ⟨w, -, -, -, -, hm, -⟩ := wit_of_mem hok hv; exact_mod_cast hm
    · obtain ⟨w, -, -, -, -, hm, -⟩ := wit_of_mem hok hv
      have := hm.neg; push_cast; exact this
  y_ne h L y hy := by
    obtain ⟨v, hv, rfl | rfl⟩ := mem_yFin.mp hy
    · obtain ⟨w, -, -, -, -, -, h1, -⟩ := wit_of_mem hok hv; omega
    · obtain ⟨w, -, -, -, -, -, h1, -⟩ := wit_of_mem hok hv; omega
  y_lt h L y hy := by
    obtain ⟨v, hv, rfl | rfl⟩ := mem_yFin.mp hy
    · obtain ⟨w, -, -, -, -, -, -, h64, -⟩ := wit_of_mem hok hv
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast h64
    · obtain ⟨w, -, -, -, -, -, -, h64, -⟩ := wit_of_mem hok hv
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast h64
  y_disj h L L' y hy hy' := by
    obtain ⟨v, hv, hyv⟩ := mem_yFin.mp hy
    obtain ⟨v', hv', hyv'⟩ := mem_yFin.mp hy'
    obtain ⟨w, -, -, -, -, -, h1, -⟩ := wit_of_mem hok hv
    obtain ⟨-, w', -, -, -, -, -, h1', -⟩ := wit_of_mem hok hv'
    have hvv : v = v' := by rcases hyv with rfl | rfl <;> rcases hyv' with h | h <;> omega
    subst hvv
    exact sel_disj (hs h) hv hv'
  z_makes h L z hz := by
    obtain ⟨w, -, -, -, -, hm, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hz); exact hm
  z_ge h L z hz := by
    obtain ⟨w, -, -, hq, rfl, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hz)
    exact of_decide_eq_true hq
  z_lt h L z hz := by
    obtain ⟨w, -, -, -, -, -, -, h64, -⟩ := wit_of_mem hok (List.mem_toFinset.mp hz)
    exact h64
  z_disj h L L' z hz hz' := sel_disj (hs h) (List.mem_toFinset.mp hz) (List.mem_toFinset.mp hz')

end ofWitnesses

/-! ### Counting pairs `u < x` by one merge -/

/-- How many leading entries of `us` are below `x`, and the rest of `us` (one pass). -/
def splitLt (x : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | u :: us =>
    if u < x then
      match splitLt x us with
      | (d, r) => (d + 1, r)
    else (0, u :: us)

theorem splitLt_spec (x : ℕ) : ∀ us : List ℕ,
    (splitLt x us).1 ≤ us.length ∧ (splitLt x us).2 = us.drop (splitLt x us).1 ∧
      ∀ u ∈ us.take (splitLt x us).1, u < x
  | [] => by simp [splitLt]
  | u :: us => by
    obtain ⟨ih1, ih2, ih3⟩ := splitLt_spec x us
    by_cases hu : u < x
    · have he : splitLt x (u :: us) = ((splitLt x us).1 + 1, (splitLt x us).2) := by
        simp only [splitLt, hu, ↓reduceIte]
      rw [he]
      refine ⟨by simp only [List.length_cons]; omega, by simp [ih2], ?_⟩
      intro a ha
      simp only [List.take_succ_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hu
      · exact ih3 a ha
    · simp [splitLt, hu]

/-- `Σ_x #{u < x}` for `xs` sorted, by one merge: `k` counts the entries of `us` passed so far. -/
def mergeCount : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, us, k =>
    match splitLt x us with
    | (d, r) => (k + d) + mergeCount xs r (k + d)

theorem mergeCount_cons (x : ℕ) (xs us : List ℕ) (k : ℕ) :
    mergeCount (x :: xs) us k =
      (k + (splitLt x us).1) + mergeCount xs (splitLt x us).2 (k + (splitLt x us).1) := by
  simp only [mergeCount]

theorem mergeCount_le (U : List ℕ) : ∀ (xs : List ℕ) (k : ℕ), k ≤ U.length →
    (∀ x ∈ xs, ∀ u ∈ U.take k, u < x) → xs.Pairwise (· ≤ ·) →
    mergeCount xs (U.drop k) k ≤ (xs.map fun x => (U.filter fun u => decide (u < x)).length).sum
  | [], _, _, _, _ => by simp [mergeCount]
  | x :: xs, k, hk, hlt, hsort => by
    rw [mergeCount_cons]
    obtain ⟨hd, hr, hall⟩ := splitLt_spec x (U.drop k)
    set d := (splitLt x (U.drop k)).1 with hddef
    have hdk : k + d ≤ U.length := by simp at hd; omega
    -- every entry of U.take (k + d) is below x
    have hbelow : ∀ u ∈ U.take (k + d), u < x := by
      intro u hu
      rw [List.take_add, List.mem_append] at hu
      rcases hu with hu | hu
      · exact hlt x List.mem_cons_self u hu
      · exact hall u hu
    have hcount : k + d ≤ (U.filter fun u => decide (u < x)).length := by
      have h1 : (U.take (k + d)).filter (fun u => decide (u < x)) = U.take (k + d) :=
        List.filter_eq_self.mpr fun u hu => decide_eq_true (hbelow u hu)
      have h2 := ((List.take_sublist (k + d) U).filter fun u => decide (u < x)).length_le
      rw [h1, List.length_take, min_eq_left hdk] at h2
      exact h2
    rw [List.pairwise_cons] at hsort
    have hrest := mergeCount_le U xs (k + d) hdk
      (fun x' hx' u hu => lt_of_lt_of_le (hbelow u hu) (hsort.1 x' hx')) hsort.2
    rw [hr, List.drop_drop]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem card_pairs_eq (xs us : List ℕ) (hxs : xs.Nodup) (hus : us.Nodup) :
    ((xs.toFinset ×ˢ us.toFinset).filter fun q : ℕ × ℕ => q.2 < q.1).card =
      (xs.map fun x => (us.filter fun u => decide (u < x)).length).sum := by
  rw [Finset.card_filter, Finset.sum_product, List.sum_toFinset _ hxs]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [List.sum_toFinset _ hus]
  clear hus
  induction us with
  | nil => simp
  | cons u us ih =>
    by_cases hu : u < x
    · simp [hu, ih]; omega
    · simp [hu, ih]

/-! ### Tables of counts -/

def get2 (t : List (List ℕ)) (i j : ℕ) : ℕ := (t.getD i []).getD j 0
def get3 (t : List (List (List ℕ))) (i j k : ℕ) : ℕ := ((t.getD i []).getD j []).getD k 0
def get4 (t : List (List (List (List ℕ)))) (i j k l : ℕ) : ℕ :=
  (((t.getD i []).getD j []).getD k []).getD l 0

/-- Counts read from tables `base[h][L1][L]`, `w[h][L1][g][Lu]`, `yc[g][Ly]`; zero outside the
phases `< P` and the lengths `≤ M`. -/
def SlotCounts.ofTables (P M : ℕ) (tb : List (List (List ℕ))) (tw : List (List (List (List ℕ))))
    (ty : List (List ℕ)) : SlotCounts where
  base h L1 L := if h < P ∧ L1 ≤ M ∧ L ≤ M then get3 tb h L1 L else 0
  w h L1 g Lu := if h < P ∧ L1 ≤ M ∧ g < P ∧ Lu ≤ M then get4 tw h L1 g Lu else 0
  yc g Ly := if g < P ∧ Ly ≤ M then get2 ty g Ly else 0

/-- What the kernel checks of the tables, against the witness lists. -/
def TablesOk (P M zmin : ℕ) (W : ℕ → List SWit) (tb : List (List (List ℕ)))
    (tw : List (List (List (List ℕ)))) (ty : List (List ℕ)) : Prop :=
  (∀ h < P, ∀ L1 < M + 1, ∀ L < M + 1,
    get3 tb h L1 L ≤ (sel (W h) L1 qX).length * (sel (W ((h + L1) % P)) L (qZ zmin)).length) ∧
  (∀ h < P, ∀ L1 < M + 1, ∀ g < P, ∀ Lu < M + 1,
    get4 tw h L1 g Lu ≤ mergeCount (sel (W h) L1 qX) (uList (W g) Lu) 0) ∧
  (∀ g < P, ∀ Ly < M + 1,
    get2 ty g Ly ≤ if Ly = 0 then 1 else 2 * (sel (W g) Ly qY).length)

section counts

variable {b : ℕ} {p : List ℕ} {W : ℕ → List SWit} {zmin : ℕ}
  {hok : ∀ h, (W h).all (SWit.ok b p h) = true} {hs : ∀ h, strictInc ((W h).map (·.v)) = true}

theorem card_yFin (hok : ∀ h, (W h).all (SWit.ok b p h) = true)
    (hs : ∀ h, strictInc ((W h).map (·.v)) = true) (g L : ℕ) :
    (yFin (W g) L).card = 2 * (sel (W g) L qY).length := by
  have hnd := sel_nodup (hs g) L qY
  have h1 : ((sel (W g) L qY).map fun v : ℕ => (v : ℤ)).Nodup :=
    hnd.map fun a b hab => by exact_mod_cast hab
  have h2 : ((sel (W g) L qY).map fun v : ℕ => -(v : ℤ)).Nodup :=
    hnd.map fun a b hab => by simpa using hab
  unfold yFin
  rw [Finset.card_union_of_disjoint, List.toFinset_card_of_nodup h1,
    List.toFinset_card_of_nodup h2, List.length_map, List.length_map]
  · ring
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [List.mem_toFinset, List.mem_map] at hy hy'
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨v', hv', hvv⟩ := hy'
    obtain ⟨w, -, -, -, -, -, h1, -⟩ := wit_of_mem hok hv
    omega

/-- **Checked tables bound the counts** that `count_le_card` needs. -/
theorem tables_bounds (P M : ℕ) (hP : p.length = P) (tb tw ty)
    (hT : TablesOk P M zmin W tb tw ty) :
    let C := SlotCert.ofWitnesses b p W zmin hok hs
    let K := SlotCounts.ofTables P M tb tw ty
    (∀ h L1 L, K.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % p.length) L).card) ∧
    (∀ h L1 g Lu, K.w h L1 g Lu ≤ (C.pairs h L1 g Lu).card) ∧
    (∀ g Ly, K.yc g Ly ≤ (C.yOpts g Ly).card) := by
  intro C K
  obtain ⟨hb, hw, hy⟩ := hT
  refine ⟨fun h L1 L => ?_, fun h L1 g Lu => ?_, fun g Ly => ?_⟩
  · show (if h < P ∧ L1 ≤ M ∧ L ≤ M then get3 tb h L1 L else 0) ≤ _
    split_ifs with hc
    · have := hb h hc.1 L1 (by omega) L (by omega)
      show _ ≤ (sel (W h) L1 qX).toFinset.card * (sel (W ((h + L1) % p.length)) L (qZ zmin)).toFinset.card
      rw [List.toFinset_card_of_nodup (sel_nodup (hs _) _ _),
        List.toFinset_card_of_nodup (sel_nodup (hs _) _ _), hP]
      exact this
    · exact Nat.zero_le _
  · show (if h < P ∧ L1 ≤ M ∧ g < P ∧ Lu ≤ M then get4 tw h L1 g Lu else 0) ≤ _
    split_ifs with hc
    · have := hw h hc.1 L1 (by omega) g hc.2.2.1 Lu (by omega)
      have hu : C.uOpts g Lu = (uList (W g) Lu).toFinset := by
        show (if Lu = 0 then {1} else (sel (W g) Lu qU).toFinset) = _
        unfold uList; split_ifs <;> simp
      have hund : (uList (W g) Lu).Nodup := by
        unfold uList; split_ifs
        · simp
        · exact sel_nodup (hs g) Lu qU
      show _ ≤ ((C.X h L1 ×ˢ C.uOpts g Lu).filter fun q => q.2 < q.1).card
      rw [hu, show C.X h L1 = (sel (W h) L1 qX).toFinset from rfl,
        card_pairs_eq _ _ (sel_nodup (hs h) L1 qX) hund]
      refine this.trans ?_
      have := mergeCount_le (uList (W g) Lu) (sel (W h) L1 qX) 0 (Nat.zero_le _) (by simp)
        ((sel_pairwise (hs h) L1 qX).imp le_of_lt)
      simpa using this
    · exact Nat.zero_le _
  · show (if g < P ∧ Ly ≤ M then get2 ty g Ly else 0) ≤ _
    split_ifs with hc
    · have := hy g hc.1 Ly (by omega)
      show _ ≤ (if Ly = 0 then {0} else yFin (W g) Ly).card
      split_ifs at this ⊢ with h0
      · simpa using this
      · rw [card_yFin hok hs]; exact this
    · exact Nat.zero_le _

end counts

/-! ### The growth check in natural numbers -/

/-- The right side of the one-level check, times `mn^(3M)`, at `μ = mn / md`. -/
def stepRHS (P M : ℕ) (K : SlotCounts) (mn md : ℕ) (vt : List (List ℕ)) (h e : ℕ) : ℕ :=
  ((List.range M).map fun i => ((List.range (M + 1)).map fun Lu =>
    ((List.range (M + 1)).map fun Ly =>
      K.w h (i + 1) (subMod P e (Lu + Ly)) Lu * K.yc (subMod P e Ly) Ly *
        md ^ (i + 1 + Lu + Ly) * mn ^ (3 * M - (i + 1 + Lu + Ly)) *
        get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly))).sum).sum).sum

/-- The one-level check: `v ≤ T v` at `1/μ`, multiplied by `mn^(3M)`. -/
def StepOk (P M : ℕ) (K : SlotCounts) (mn md : ℕ) (vt : List (List ℕ)) : Prop :=
  ∀ h < P, ∀ e < P, get2 vt h e * mn ^ (3 * M) ≤ stepRHS P M K mn md vt h e

theorem hstep_of_stepOk {P M : ℕ} {K : SlotCounts} {mn md : ℕ} (hmn : 0 < mn) (hmd : 0 < md)
    {vt : List (List ℕ)} (hS : StepOk P M K mn md vt) :
    ∀ h < P, ∀ e < P, (get2 vt h e : ℚ) ≤
      ∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1), ∑ Ly ∈ Finset.range (M + 1),
        (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          ((mn : ℚ) / md) ^ (i + 1 + Lu + Ly) *
            (get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℚ) := by
  intro h hh e he
  have hD : (0 : ℚ) < (mn : ℚ) ^ (3 * M) := by positivity
  have hmnq : (0 : ℚ) < mn := by exact_mod_cast hmn
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  -- each term is the natural-number term divided by mn^(3M)
  have hterm : ∀ i ∈ Finset.range M, ∀ Lu ∈ Finset.range (M + 1), ∀ Ly ∈ Finset.range (M + 1),
      (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          ((mn : ℚ) / md) ^ (i + 1 + Lu + Ly) *
            (get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℚ) =
      ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu * K.yc (subMod P e Ly) Ly *
        md ^ (i + 1 + Lu + Ly) * mn ^ (3 * M - (i + 1 + Lu + Ly)) *
        get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℕ) : ℚ) / (mn : ℚ) ^ (3 * M) := by
    intro i hi Lu hLu Ly hLy
    simp only [Finset.mem_range] at hi hLu hLy
    have hsplit : (mn : ℚ) ^ (3 * M) =
        (mn : ℚ) ^ (i + 1 + Lu + Ly) * (mn : ℚ) ^ (3 * M - (i + 1 + Lu + Ly)) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, div_pow]
    push_cast
    field_simp
  have hsum : (∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1), ∑ Ly ∈ Finset.range (M + 1),
      (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          ((mn : ℚ) / md) ^ (i + 1 + Lu + Ly) *
            (get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℚ)) =
      (stepRHS P M K mn md vt h e : ℚ) / (mn : ℚ) ^ (3 * M) := by
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun Lu hLu =>
      Finset.sum_congr rfl fun Ly hLy => hterm i hi Lu hLu Ly hLy]
    simp only [← Finset.sum_div]
    congr 1
    have hnat : stepRHS P M K mn md vt h e =
        ∑ i ∈ Finset.range M, ∑ Lu ∈ Finset.range (M + 1), ∑ Ly ∈ Finset.range (M + 1),
          K.w h (i + 1) (subMod P e (Lu + Ly)) Lu * K.yc (subMod P e Ly) Ly *
            md ^ (i + 1 + Lu + Ly) * mn ^ (3 * M - (i + 1 + Lu + Ly)) *
            get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) := by
      unfold stepRHS
      simp only [sum_range_list]
    rw [hnat]
    push_cast
    rfl
  rw [hsum, le_div_iff₀ hD]
  exact_mod_cast hS h hh e he

/-! ### Putting it together -/

/-- **Growth from checked data.** With the witnesses, tables, step check and window checked,
the layouts of `n` digits from phase `h` have at least `C₀ μ^n v` distinct values, for every
`n ≥ n₀`, where `μ = mn / md` and `C₀ = 1 / (μ^(n₀ + 3M) Vmax)`. -/
theorem growth_of_checks {b : ℕ} {p : List ℕ} {W : ℕ → List SWit} {zmin : ℕ}
    (hok : ∀ h, (W h).all (SWit.ok b p h) = true) (hs : ∀ h, strictInc ((W h).map (·.v)) = true)
    (D : SlotDecoder 64 zmin) (P M : ℕ) (hP : p.length = P) (hP0 : 0 < P)
    (tb tw ty) (hT : TablesOk P M zmin W tb tw ty)
    (mn md : ℕ) (hmd : 0 < md) (hμ : md ≤ mn) (vt : List (List ℕ)) (Vmax : ℕ)
    (hV : ∀ h < P, ∀ e < P, get2 vt h e ≤ Vmax)
    (hS : StepOk P M (SlotCounts.ofTables P M tb tw ty) mn md vt)
    (n₀ : ℕ) (hwin : ∀ n < 3 * M + 1, ∀ h < P,
      1 ≤ dpCount P M (SlotCounts.ofTables P M tb tw ty) h (n₀ + n)) :
    ∀ n, n₀ ≤ n → ∀ h < P,
      1 / (((mn : ℚ) / md) ^ (n₀ + 3 * M) * (Vmax + 1)) * ((mn : ℚ) / md) ^ n *
        (get2 vt h ((h + n) % P) : ℚ) ≤
      ((SlotCert.ofWitnesses b p W zmin hok hs).vals h n).card := by
  intro n hn h hh
  set C := SlotCert.ofWitnesses b p W zmin hok hs
  set K := SlotCounts.ofTables P M tb tw ty
  set μ : ℚ := (mn : ℚ) / md with hμdef
  have hmn : 0 < mn := by omega
  have hμ1 : 1 ≤ μ := by
    rw [hμdef, le_div_iff₀ (by exact_mod_cast hmd)]; simp; exact_mod_cast hμ
  have hμ0 : 0 < μ := by linarith
  obtain ⟨hb, hw, hy⟩ := tables_bounds (hok := hok) (hs := hs) P M hP tb tw ty hT
  have hgrow := SlotCert.dpCount_growth hP0 K μ (1 / (μ ^ (n₀ + 3 * M) * (Vmax + 1)))
    (fun h e => (get2 vt h e : ℚ)) n₀ hμ0 (by positivity) (hstep_of_stepOk hmn hmd hS)
    (by
      intro m hm1 hm2 h' hh'
      have hd := hwin (m - n₀) (by omega) h' hh'
      rw [show n₀ + (m - n₀) = m by omega] at hd
      have hv := hV h' hh' ((h' + m) % P) (Nat.mod_lt _ hP0)
      have hpow : μ ^ m ≤ μ ^ (n₀ + 3 * M) := pow_le_pow_right₀ hμ1 hm2
      have hle : 1 / (μ ^ (n₀ + 3 * M) * (Vmax + 1)) * μ ^ m *
          (get2 vt h' ((h' + m) % P) : ℚ) ≤ 1 := by
        have hA : (0 : ℚ) < μ ^ (n₀ + 3 * M) * (Vmax + 1) := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hA, one_mul]
        have hv' : (get2 vt h' ((h' + m) % P) : ℚ) ≤ Vmax + 1 := by
          have : (get2 vt h' ((h' + m) % P) : ℚ) ≤ Vmax := by exact_mod_cast hv
          linarith
        exact mul_le_mul hpow hv' (by positivity) (by positivity)
      exact hle.trans (by exact_mod_cast hd))
  have h1 := hgrow n hn h hh
  have h2 := SlotCert.dpCount_le_slotCount M K n h hh
  have h3 := SlotCert.count_le_card (C := C) D K hb hw hy n h
  rw [hP] at h3
  calc _ ≤ (dpCount P M K h n : ℚ) := h1
    _ ≤ ((C.vals h n).card : ℚ) := by exact_mod_cast h2.trans h3

end PtpLean
