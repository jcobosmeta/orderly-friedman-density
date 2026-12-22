/-
# Packed witnesses for `357…` in base 8: from checked chunks to the counts

Given a list of groups of checked chunks (`PackCheck.lean`), one group per bucket of values from
the top down (`Ordered`), this file builds the nested certificate `packCert` and bounds its counts
by numbers the kernel computes from the chunks' counts alone:

* the entries of a phase have distinct values (`ents_nodup`), so every set's size is a number of
  entries, read off packed sums (`dig`: digits in radix `2^40`);
* **the pairs.** `W` takes every pair `(x, U)` with `x ∤ U`. If `x ∣ u`, then the tag of `x`
  divides `u`, and `x ≤ u`, so `u`'s group is `x`'s or an earlier one. `go` adds up, over the
  groups, the products of the counts of such `x` and `u` by tag, for all phases and lengths at once
  (`go_eq`), and its digits bound the pairs with `x ∣ u` (`bad_le`).
-/
import OrderlyFriedman.PackCheck

namespace OrderlyFriedman.Pack
open OrderlyFriedman

/-! ### Digits of packed sums -/

theorem digit_sum {β : ℕ} (hβ : 0 < β) : ∀ (n : ℕ) (c : ℕ → ℕ), (∀ i, c i < β) → ∀ i < n,
    (∑ j ∈ Finset.range n, c j * β ^ j) / β ^ i % β = c i
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, c, hc, i, hi => by
    have hs : ∑ j ∈ Finset.range (n + 1), c j * β ^ j =
        c 0 + β * ∑ j ∈ Finset.range n, c (j + 1) * β ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl; intro j _; rw [pow_succ]; ring
    rw [hs]
    rcases i with _ | i
    · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hβ,
        Nat.div_eq_of_lt (hc 0), Nat.zero_add]
      exact digit_sum hβ n (fun j => c (j + 1)) (fun j => hc _) i (by omega)

theorem sum_pow_eq {α : Type*} (β n : ℕ) (f : α → ℕ) : ∀ l : List α, (∀ a ∈ l, f a < n) →
    (l.map fun a => β ^ f a).sum =
      ∑ j ∈ Finset.range n, l.countP (fun a => f a == j) * β ^ j
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, sum_pow_eq β n f l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    have ha := h a List.mem_cons_self
    have : ∀ j, (a :: l).countP (fun a => f a == j) * β ^ j =
        (if f a = j then β ^ j else 0) + l.countP (fun a => f a == j) * β ^ j := by
      intro j
      rw [List.countP_cons]
      by_cases hj : f a = j <;> simp [hj]; ring
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr ha)]

/-- **Counts are digits**: `Σ β^(f a)` over a list has the count of `f a = i` as its digit `i`. -/
theorem dig {α : Type*} {β n : ℕ} (hβ : 0 < β) {f : α → ℕ} {l : List α} (h : ∀ a ∈ l, f a < n)
    (hc : ∀ i, l.countP (fun a => f a == i) < β) {i : ℕ} (hi : i < n) :
    (l.map fun a => β ^ f a).sum / β ^ i % β = l.countP (fun a => f a == i) := by
  rw [sum_pow_eq β n f l h]
  exact digit_sum hβ n _ hc i hi

theorem wsum_cons (m : ℕ) (q : Ent → Bool) (e : Ent) (l : List Ent) :
    wsum m q (e :: l) = bif q e then wsum m q l + B ^ (m * (7 - e.L)) else wsum m q l := rfl

theorem wsum_eq (m : ℕ) (q : Ent → Bool) : ∀ l : List Ent,
    wsum m q l = ((l.filter q).map fun e => B ^ (m * (7 - e.L))).sum
  | [] => rfl
  | e :: l => by
    unfold wsum
    rw [wsum_eq m q l]
    cases h : q e <;> simp [h, add_comm]

/-! ### The entries -/

abbrev Grp := ℕ × List Ch

/-- The entries of a group, with their phases. -/
def gE (g : Grp) : List (ℕ × Ent) := g.2.flatMap fun c => c.E.map fun e => (c.h, e)

/-- The groups go down: every chunk of a group lies in `[g.1, bound)`, and two chunks of a group
with the same phase don't overlap (the earlier one is above). -/
def ordOk : List Grp → ℕ → Bool
  | [], _ => true
  | g :: gs, bd => (Nat.ble 1 g.1 && Nat.ble g.1 bd) && (g.2.all (fun c => Nat.ble g.1 c.lo && Nat.ble c.hi bd) &&
      (decide (g.2.Pairwise fun c d => c.h = d.h → d.hi ≤ c.lo) && ordOk gs g.1))

/-- All entries, from the top group down. -/
def allE (gs : List Grp) : List (ℕ × Ent) := gs.flatMap gE

/-- Checked groups. -/
structure GOk (gs : List Grp) (bd : ℕ) : Prop where
  valid : ∀ g ∈ gs, ∀ c ∈ g.2, c.Valid
  ord : ordOk gs bd = true

theorem GOk.of {gs : List Grp} {bd : ℕ} (h : gs.all (fun g => g.2.all Ch.ok) = true)
    (ho : ordOk gs bd = true) : GOk gs bd :=
  ⟨fun _ hg _ hc => Ch.ok_spec (List.all_eq_true.mp (List.all_eq_true.mp h _ hg) _ hc), ho⟩

theorem ordOk_cons {g : Grp} {gs : List Grp} {bd : ℕ} (h : ordOk (g :: gs) bd = true) :
    (1 ≤ g.1 ∧ g.1 ≤ bd) ∧ (∀ c ∈ g.2, g.1 ≤ c.lo ∧ c.hi ≤ bd) ∧
      g.2.Pairwise (fun c d => c.h = d.h → d.hi ≤ c.lo) ∧ ordOk gs g.1 = true := by
  simp only [ordOk, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem GOk.tail {g : Grp} {gs : List Grp} {bd : ℕ} (h : GOk (g :: gs) bd) : GOk gs g.1 :=
  ⟨fun g' hg => h.valid g' (List.mem_cons_of_mem _ hg), (ordOk_cons h.ord).2.2.2⟩

theorem mem_gE {g : Grp} {p : ℕ × Ent} : p ∈ gE g ↔ ∃ c ∈ g.2, p.1 = c.h ∧ p.2 ∈ c.E := by
  obtain ⟨h, e⟩ := p
  simp only [gE, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, e', he, rfl, rfl⟩; exact ⟨c, hc, rfl, he⟩
  · rintro ⟨c, hc, rfl, he⟩; exact ⟨c, hc, e, he, rfl, rfl⟩

theorem GOk.head_mem {g : Grp} {gs : List Grp} {bd : ℕ} (h : GOk (g :: gs) bd) {p : ℕ × Ent}
    (hp : p ∈ gE g) : p.1 < 3 ∧ Good p.1 p.2 ∧ 1 ≤ p.2.v ∧ g.1 ≤ p.2.v ∧ p.2.v < bd := by
  obtain ⟨c, hc, h1, he⟩ := mem_gE.mp hp
  have hv := h.valid g List.mem_cons_self c hc
  obtain ⟨hg, hlo, hhi⟩ := hv.good _ he
  obtain ⟨h0, hb, -, -⟩ := ordOk_cons h.ord
  obtain ⟨hb1, hb2⟩ := hb c hc
  rw [h1]
  exact ⟨hv.h3, hg, by omega, by omega, by omega⟩

theorem GOk.mem : ∀ {gs : List Grp} {bd : ℕ}, GOk gs bd → ∀ p ∈ allE gs,
    p.1 < 3 ∧ Good p.1 p.2 ∧ 1 ≤ p.2.v ∧ p.2.v < bd
  | [], _, _, p, hp => by simp [allE] at hp
  | g :: gs, bd, h, p, hp => by
    simp only [allE, List.flatMap_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨a, b, c, -, d⟩ := h.head_mem hp; exact ⟨a, b, c, d⟩
    · obtain ⟨a, b, c, d⟩ := h.tail.mem p hp
      refine ⟨a, b, c, ?_⟩
      have := (ordOk_cons h.ord).1
      omega

/-- Two entries of one phase have different values. -/
theorem GOk.pairwise : ∀ {gs : List Grp} {bd : ℕ}, GOk gs bd →
    (allE gs).Pairwise fun p q => p.1 = q.1 → p.2.v ≠ q.2.v
  | [], _, _ => by simp [allE]
  | g :: gs, bd, h => by
    simp only [allE, List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨?_, h.tail.pairwise, fun p hp q hq _ => ?_⟩
    · obtain ⟨-, -, hP, -⟩ := ordOk_cons h.ord
      have hv := h.valid g List.mem_cons_self
      refine List.pairwise_flatMap.mpr ⟨fun c hc => ?_, hP.imp_of_mem fun {c d} hc hd hcd => ?_⟩
      · exact List.pairwise_map.mpr ((hv c hc).sorted.imp fun {a d} (hlt : a.v < d.v) _ => ne_of_lt hlt)
      · intro p hp q hq hpq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq
        have h1 := ((hv c hc).good e he).2.1
        have h2 := ((hv d hd).good e' he').2.2
        have h3 := hcd hpq
        simp only
        omega
    · have h1 := (h.head_mem hp).2.2.2.1
      have h2 := (h.tail.mem q hq).2.2.2
      omega

/-! ### The value sets -/

/-- The values of phase `h` and length `L` that pass `q`. -/
def vs (gs : List Grp) (h L : ℕ) (q : Ent → Bool) : List ℕ :=
  ((allE gs).filter fun p => p.1 == h && (p.2.L == L && q p.2)).map (·.2.v)

def qX (e : Ent) : Bool := decide (e.t ∈ TS)
def qU (e : Ent) : Bool := Nat.ble 2 e.v
def qA (_ : Ent) : Bool := true

theorem mem_vs {gs : List Grp} {h L : ℕ} {q : Ent → Bool} {v : ℕ} :
    v ∈ vs gs h L q ↔ ∃ p ∈ allE gs, p.1 = h ∧ p.2.L = L ∧ q p.2 = true ∧ p.2.v = v := by
  simp [vs, and_assoc]

theorem vs_nodup {gs : List Grp} {bd : ℕ} (hg : GOk gs bd) (h L : ℕ) (q : Ent → Bool) :
    (vs gs h L q).Nodup := by
  refine List.pairwise_map.mpr ((hg.pairwise.sublist List.filter_sublist).imp_of_mem
    fun {p p'} hp hp' hne => ?_)
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hp hp'
  exact hne (hp.2.1.trans hp'.2.1.symm)

theorem vs_disj {gs : List Grp} {bd : ℕ} (hg : GOk gs bd) {h L L' : ℕ} {q q' : Ent → Bool}
    {v : ℕ} (h1 : v ∈ vs gs h L q) (h2 : v ∈ vs gs h L' q') : L = L' := by
  obtain ⟨p, hp, hh, hL, -, hv⟩ := mem_vs.mp h1
  obtain ⟨p', hp', hh', hL', -, hv'⟩ := mem_vs.mp h2
  by_contra hne
  have hpp : p ≠ p' := by rintro rfl; exact hne (hL.symm.trans hL')
  have : Std.Symm fun p q : ℕ × Ent => p.1 = q.1 → p.2.v ≠ q.2.v :=
    ⟨fun _ _ hab h => (hab h.symm).symm⟩
  exact hg.pairwise.forall hp hp' hpp (hh.trans hh'.symm) (hv.trans hv'.symm)

theorem vs_good {gs : List Grp} {bd : ℕ} (hg : GOk gs bd) {h L : ℕ} {q : Ent → Bool} {v : ℕ}
    (hv : v ∈ vs gs h L q) : Makes 8 (piece pat8 h L) (v : ℚ) ∧ 1 ≤ v ∧ v < bd := by
  obtain ⟨p, hp, rfl, rfl, -, rfl⟩ := mem_vs.mp hv
  obtain ⟨-, hG, h1, h2⟩ := hg.mem p hp
  exact ⟨hG.2.2.1, h1, h2⟩

theorem zero_not_mem_TS : 0 ∉ TS := by decide

theorem vs_x {gs : List Grp} (hg : GOk gs (2 ^ 64)) {h L v : ℕ} (hv : v ∈ vs gs h L qX) :
    2 ≤ v ∧ ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ v := by
  obtain ⟨p, hp, rfl, rfl, hq, rfl⟩ := mem_vs.mp hv
  obtain ⟨-, hG, h1, h2⟩ := hg.mem p hp
  have ht : p.2.t ≠ 0 := fun h0 => zero_not_mem_TS (h0 ▸ of_decide_eq_true hq)
  obtain ⟨-, h3, h4⟩ := hG.2.2.2 ht
  exact ⟨h3, h4 h2⟩

/-- `±v` for the values of a piece. -/
def yF (gs : List Grp) (h L : ℕ) : Finset ℤ :=
  (vs gs h L qA).toFinset.image (fun v : ℕ => (v : ℤ)) ∪
    (vs gs h L qA).toFinset.image (fun v : ℕ => -(v : ℤ))

theorem mem_yF {gs : List Grp} {h L : ℕ} {y : ℤ} :
    y ∈ yF gs h L ↔ ∃ v ∈ vs gs h L qA, y = v ∨ y = -(v : ℤ) := by
  simp only [yF, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩
  · rintro ⟨v, hv, rfl | rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

/-- The `u` slot: absent (`1`) or a value `≥ 2`. -/
def uF (gs : List Grp) (g Lu : ℕ) : Finset ℕ :=
  if Lu = 0 then {1} else (vs gs g Lu qU).toFinset

/-- **The nested certificate of checked chunks**; the pairs are all those with `x ∤ U`. -/
def packCert (gs : List Grp) (hg : GOk gs (2 ^ 64)) : NestCert 8 pat8 where
  B := 64
  Bz := 64
  zmin := 73
  X h L := (vs gs h L qX).toFinset
  U h L := (vs gs h L qU).toFinset
  Y h L := yF gs h L
  Z h L := (vs gs h L qz).toFinset
  W h L1 g Lu := ((vs gs h L1 qX).toFinset ×ˢ uF gs g Lu).filter fun q => ¬ q.1 ∣ q.2
  x_makes h L x hx := (vs_good hg (List.mem_toFinset.mp hx)).1
  x_two h L x hx := (vs_x hg (List.mem_toFinset.mp hx)).1
  x_lt h L x hx := (vs_good hg (List.mem_toFinset.mp hx)).2.2
  x_notpow h L x hx := (vs_x hg (List.mem_toFinset.mp hx)).2
  x_disj h L L' x hx hx' := vs_disj hg (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx')
  u_makes h L x hx := (vs_good hg (List.mem_toFinset.mp hx)).1
  u_two h L x hx := by
    obtain ⟨p, -, -, -, hq, rfl⟩ := mem_vs.mp (List.mem_toFinset.mp hx)
    exact Nat.le_of_ble_eq_true hq
  u_lt h L x hx := (vs_good hg (List.mem_toFinset.mp hx)).2.2
  u_disj h L L' x hx hx' := vs_disj hg (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx')
  y_makes h L y hy := by
    obtain ⟨v, hv, rfl | rfl⟩ := mem_yF.mp hy
    · exact_mod_cast (vs_good hg hv).1
    · have := (vs_good hg hv).1.neg; push_cast; exact this
  y_ne h L y hy := by
    obtain ⟨v, hv, rfl | rfl⟩ := mem_yF.mp hy <;> have := (vs_good hg hv).2.1 <;> omega
  y_lt h L y hy := by
    obtain ⟨v, hv, rfl | rfl⟩ := mem_yF.mp hy
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast (vs_good hg hv).2.2
    · rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast (vs_good hg hv).2.2
  y_disj h L L' y hy hy' := by
    obtain ⟨v, hv, h1⟩ := mem_yF.mp hy
    obtain ⟨v', hv', h2⟩ := mem_yF.mp hy'
    have h3 := (vs_good hg hv).2.1
    have h4 := (vs_good hg hv').2.1
    have : v = v' := by rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega
    subst this
    exact vs_disj hg hv hv'
  z_makes h L x hx := (vs_good hg (List.mem_toFinset.mp hx)).1
  z_ge h L x hx := by
    obtain ⟨p, -, -, -, hq, rfl⟩ := mem_vs.mp (List.mem_toFinset.mp hx)
    exact Nat.le_of_ble_eq_true hq
  z_lt h L x hx := (vs_good hg (List.mem_toFinset.mp hx)).2.2
  z_disj h L L' x hx hx' := vs_disj hg (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx')
  w_x h L1 g Lu q hq := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  w_u h L1 g Lu q hq := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
  w_ndvd h L1 g Lu q hq := (Finset.mem_filter.mp hq).2

/-! ### Sizes of the sets -/

/-- A sum over the chunks of phase `h`. -/
def tot (f : Ch → ℕ) (h : ℕ) : List Grp → ℕ
  | [] => 0
  | g :: gs => (g.2.map fun c => bif Nat.beq c.h h then f c else 0).sum + tot f h gs

theorem tot_eq (m : ℕ) (q : Ent → Bool) (f : Ch → ℕ) (h : ℕ) : ∀ gs : List Grp,
    (∀ g ∈ gs, ∀ c ∈ g.2, f c = wsum m q c.E) →
    tot f h gs = (((allE gs).filter fun p => p.1 == h && q p.2).map
      fun p => B ^ (m * (7 - p.2.L))).sum
  | [], _ => by simp [tot, allE]
  | g :: gs, hf => by
    rw [tot, tot_eq m q f h gs fun g' hg => hf g' (List.mem_cons_of_mem _ hg)]
    simp only [allE, List.flatMap_cons, List.filter_append, List.map_append, List.sum_append]
    congr 1
    replace hf := hf g List.mem_cons_self
    obtain ⟨lo, cs⟩ := g
    simp only [gE] at hf ⊢
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
        List.map_append, List.sum_append]
      rw [ih (List.forall_mem_cons.mp hf).2]
      congr 1
      rw [hf c List.mem_cons_self, wsum_eq, List.filter_map, List.map_map]
      by_cases hc : c.h = h
      · simp only [hc, Nat.beq_refl, Bool.cond_true]
        congr 2
        apply List.filter_congr; intro e _; simp
      · have h1 : Nat.beq c.h h = false := by
          rw [Bool.eq_false_iff]; intro h2; exact hc (Nat.eq_of_beq_eq_true h2)
        have h2 : (c.E.filter ((fun p : ℕ × Ent => p.1 == h && q p.2) ∘ fun e => (c.h, e))) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro e _; simp [hc]
        rw [h1, h2]; rfl

theorem B_pos : 0 < B := by unfold B; positivity

theorem vs_length (gs : List Grp) (h L : ℕ) (q : Ent → Bool) :
    (vs gs h L q).length = ((allE gs).filter fun p => p.1 == h && q p.2).countP
      (fun p => p.2.L == L) := by
  rw [vs, List.length_map, List.countP_eq_length_filter, List.filter_filter]
  congr 1
  apply List.filter_congr; intro p _
  cases p.1 == h <;> cases q p.2 <;> cases p.2.L == L <;> rfl

/-- The number of values of one length, as a digit of a sum over the chunks. -/
theorem vs_card {gs : List Grp} {bd m : ℕ} (hg : GOk gs bd) (hm : 0 < m) (hn : (allE gs).length < B)
    {q : Ent → Bool} {f : Ch → ℕ} (hf : ∀ g ∈ gs, ∀ c ∈ g.2, f c = wsum m q c.E) (h : ℕ) {L : ℕ}
    (h1 : 1 ≤ L) (h8 : L < 8) :
    tot f h gs / B ^ (m * (7 - L)) % B = (vs gs h L q).length := by
  have hL : ∀ p ∈ (allE gs).filter (fun p => p.1 == h && q p.2), 1 ≤ p.2.L ∧ p.2.L < 8 := by
    intro p hp
    have := (hg.mem p (List.mem_filter.mp hp).1).2.1
    exact ⟨this.1, this.2.1⟩
  rw [tot_eq m q f h gs hf, vs_length, dig B_pos (n := m * 7 + 1)]
  · apply List.countP_congr
    intro p hp
    obtain ⟨h2, h3⟩ := hL p hp
    simp only [beq_iff_eq]
    constructor
    · intro he
      have := Nat.eq_of_mul_eq_mul_left hm he
      omega
    · intro he; rw [he]
  · intro p _
    have := Nat.mul_le_mul_left m (Nat.sub_le 7 p.2.L)
    omega
  · intro i
    exact lt_of_le_of_lt (List.countP_le_length.trans (List.length_filter_le _ _)) hn
  · have := Nat.mul_le_mul_left m (Nat.sub_le 7 L)
    omega

/-! ### The pairs -/

def idxX (p : ℕ × Ent) : ℕ := 147 * p.1 + (7 - p.2.L)
def idxU (p : ℕ × Ent) : ℕ := 49 * p.1 + 7 * (7 - p.2.L)

/-- Add the `u` counts of a chunk of phase `h`. -/
def addU (h : ℕ) (su acc : List ℕ) : List ℕ := List.zipWith (fun s a => s * B ^ (49 * h) + a) su acc

def addG (cs : List Ch) (acc : List ℕ) : List ℕ := cs.foldr (fun c a => addU c.h c.su a) acc

def dot : List ℕ → List ℕ → ℕ
  | s :: ss, a :: as => s * a + dot ss as
  | _, _ => 0

def xG (acc : List ℕ) : List Ch → ℕ
  | [] => 0
  | c :: cs => B ^ (147 * c.h) * dot c.sx acc + xG acc cs

/-- The pairs `(x, u)` with `x`'s tag dividing `u` and `u`'s group not after `x`'s, packed. -/
def go : List Grp → List ℕ → ℕ
  | [], _ => 0
  | g :: gs, acc => xG (addG g.2 acc) g.2 + go gs (addG g.2 acc)

abbrev PE := ℕ × Ent

/-- The pairs of `X × U` that the tags allow. -/
def trip (X U : List PE) : List (PE × PE) :=
  X.flatMap fun x => if x.2.t ∈ TS then (U.filter fun u => qu x.2.t u.2).map fun u => (x, u) else []

def trips : List Grp → List PE → List (PE × PE)
  | [], _ => []
  | g :: gs, Us => trip (gE g) (gE g ++ Us) ++ trips gs (gE g ++ Us)

def uS (t : ℕ) (U : List PE) : ℕ := ((U.filter fun u => qu t u.2).map fun u => B ^ idxU u).sum

def idxP (z : PE × PE) : ℕ := idxX z.1 + idxU z.2

theorem uS_append (t : ℕ) (U V : List PE) : uS t (U ++ V) = uS t U + uS t V := by
  simp [uS]

theorem uS_chunk (t h : ℕ) (E : List Ent) :
    uS t (E.map fun e => (h, e)) = wsum 7 (qu t) E * B ^ (49 * h) := by
  rw [uS, wsum_eq, List.filter_map, List.map_map, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left; intro e _
  simp only [Function.comp, idxU, pow_add]; ring

theorem addG_eq : ∀ (cs : List Ch) (Us : List PE), (∀ c ∈ cs, c.Valid) →
    addG cs (TS.map fun t => uS t Us) =
      TS.map fun t => uS t ((cs.flatMap fun c => c.E.map fun e => (c.h, e)) ++ Us)
  | [], _, _ => by simp [addG]
  | c :: cs, Us, h => by
    have ih := addG_eq cs Us fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    rw [addG] at ih ⊢
    rw [List.foldr_cons, ih, (h c List.mem_cons_self).su, addU, List.zipWith_map, List.zipWith_self]
    apply List.map_congr_left; intro t _
    rw [List.flatMap_cons, List.append_assoc, uS_append t (c.E.map _), uS_chunk]

theorem dot_map (f g : ℕ → ℕ) : ∀ l : List ℕ, dot (l.map f) (l.map g) = (l.map fun t => f t * g t).sum
  | [] => rfl
  | t :: l => by simp [dot, dot_map f g l]

theorem sum_single (a : ℕ) (f : ℕ → ℕ) : ∀ l : List ℕ, l.Nodup →
    (l.map fun t => if a = t then f t else 0).sum = if a ∈ l then f a else 0
  | [], _ => by simp
  | t :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, sum_single a f l h.2]
    by_cases hat : a = t
    · subst hat; simp [h.1]
    · simp [hat]

theorem TS_nodup : TS.Nodup := by decide

attribute [local irreducible] B TS

theorem trip_sum (X U : List PE) : ((trip X U).map fun z => B ^ idxP z).sum =
    (X.map fun x => if x.2.t ∈ TS then B ^ idxX x * uS x.2.t U else 0).sum := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [trip, List.flatMap_cons, List.map_append, List.sum_append]
    rw [trip] at ih
    rw [ih, List.map_cons, List.sum_cons]
    congr 1
    split_ifs
    · rw [List.map_map, uS, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left; intro u _
      simp only [Function.comp, idxP, pow_add]
    · rfl

theorem trip_append (X X' U : List PE) : trip (X ++ X') U = trip X U ++ trip X' U := by
  simp [trip]

/-- The products by tag of one chunk. -/
theorem dot_chunk {c : Ch} (hc : c.Valid) (F : ℕ → ℕ) :
    B ^ (147 * c.h) * dot c.sx (TS.map F) = ((c.E.map fun e => (c.h, e)).map fun x : PE =>
      if x.2.t ∈ TS then B ^ idxX x * F x.2.t else 0).sum := by
  rw [hc.sx, dot_map, List.map_map]
  generalize c.E = E
  induction E with
  | nil => simp [wsum]
  | cons e E ih =>
    have h1 : ∀ t, wsum 1 (qx t) (e :: E) * F t =
        wsum 1 (qx t) E * F t + if e.t = t then B ^ (7 - e.L) * F t else 0 := by
      intro t
      rw [wsum_cons]
      by_cases h : e.t = t
      · have : qx t e = true := by rw [qx, h, Nat.beq_refl]
        rw [this, Bool.cond_true, ite_eq_left h, one_mul, Nat.add_mul]
      · have : qx t e = false := by
          rw [Bool.eq_false_iff]; intro h2; exact h (Nat.eq_of_beq_eq_true h2)
        rw [this, Bool.cond_false, ite_eq_right h, Nat.add_zero]
    simp only [h1]
    rw [List.sum_map_add, sum_single e.t (fun t => B ^ (7 - e.L) * F t) TS TS_nodup, List.map_cons, List.sum_cons, ← ih, Nat.mul_add,
      Nat.add_comm]
    congr 1
    simp only [Function.comp]
    split_ifs
    · rw [idxX, pow_add]; ring
    · simp

theorem xG_eq (F : ℕ → ℕ) : ∀ cs : List Ch, (∀ c ∈ cs, c.Valid) →
    xG (TS.map F) cs = ((cs.flatMap fun c => c.E.map fun e => (c.h, e)).map fun x : PE =>
      if x.2.t ∈ TS then B ^ idxX x * F x.2.t else 0).sum
  | [], _ => rfl
  | c :: cs, h => by
    rw [xG, xG_eq F cs fun c' hc => h c' (List.mem_cons_of_mem _ hc),
      dot_chunk (h c List.mem_cons_self), List.flatMap_cons, List.map_append, List.sum_append]

/-- **What `go` adds up.** -/
theorem go_eq : ∀ (gs : List Grp) (Us : List PE), (∀ g ∈ gs, ∀ c ∈ g.2, c.Valid) →
    go gs (TS.map fun t => uS t Us) = ((trips gs Us).map fun z => B ^ idxP z).sum
  | [], _, _ => rfl
  | g :: gs, Us, h => by
    have hg := h g List.mem_cons_self
    rw [go, addG_eq g.2 Us hg, ← gE, go_eq gs _ fun g' hg' => h g' (List.mem_cons_of_mem _ hg'),
      trips, List.map_append, List.sum_append, trip_sum, xG_eq _ g.2 hg]
    rfl

theorem trip_length (X U : List PE) : (trip X U).length ≤ X.length * U.length := by
  induction X with
  | nil => simp [trip]
  | cons x X ih =>
    rw [trip, List.flatMap_cons, List.length_append]
    rw [trip] at ih
    have : (if x.2.t ∈ TS then (U.filter fun u => qu x.2.t u.2).map fun u => (x, u) else []).length ≤
        U.length := by
      split_ifs
      · rw [List.length_map]; exact List.length_filter_le _ _
      · simp
    rw [List.length_cons, Nat.add_mul]
    omega

theorem trips_length : ∀ (gs : List Grp) (Us : List PE),
    (trips gs Us).length ≤ (allE gs).length * ((allE gs).length + Us.length)
  | [], _ => by simp [trips]
  | g :: gs, Us => by
    have h1 := trip_length (gE g) (gE g ++ Us)
    have h2 := trips_length gs (gE g ++ Us)
    simp only [trips, allE, List.flatMap_cons, List.length_append] at h1 h2 ⊢
    nlinarith

theorem mem_trip {X U : List PE} {z : PE × PE} (h : z ∈ trip X U) : z.1 ∈ X ∧ z.2 ∈ U := by
  simp only [trip, List.mem_flatMap] at h
  obtain ⟨x, hx, hz⟩ := h
  split_ifs at hz
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact ⟨hx, (List.mem_filter.mp hu).1⟩
  · simp at hz

theorem mem_trips : ∀ {gs : List Grp} {Us : List PE} {z : PE × PE}, z ∈ trips gs Us →
    z.1 ∈ allE gs ∧ z.2 ∈ allE gs ++ Us
  | [], _, _, h => by simp [trips] at h
  | g :: gs, Us, z, h => by
    simp only [trips, List.mem_append] at h
    simp only [allE, List.flatMap_cons, List.mem_append]
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := mem_trip h
      rw [List.mem_append] at h2
      tauto
    · obtain ⟨h1, h2⟩ := mem_trips h
      simp only [allE, List.mem_append] at h1 h2
      tauto

/-- The number of pairs of `X × U` with `Q`. -/
def cnt (Q : PE → PE → Bool) (X U : List PE) : ℕ := (X.map fun x => U.countP (Q x)).sum

theorem cnt_le_trip {Q : PE → PE → Bool} {i : ℕ}
    (hQ : ∀ x u, Q x u = true → x.2.t ∈ TS ∧ qu x.2.t u.2 = true ∧ idxP (x, u) = i) (X U : List PE) :
    cnt Q X U ≤ (trip X U).countP fun z => idxP z == i := by
  induction X with
  | nil => simp [cnt]
  | cons x X ih =>
    rw [trip, List.flatMap_cons, List.countP_append]
    rw [trip] at ih
    rw [cnt, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    split_ifs with ht
    · rw [List.countP_map, List.countP_filter]
      apply List.countP_mono_left
      intro u _ hu
      obtain ⟨-, h2, h3⟩ := hQ x u hu
      simp [h2, h3]
    · rw [List.countP_eq_zero.mpr]
      · exact Nat.zero_le _
      · intro u _ hu; exact ht (hQ x u hu).1

/-- **The pairs that divide are among those `go` counts**: `u` can't be in a later group. -/
theorem cnt_le_trips {Q : PE → PE → Bool} {i : ℕ}
    (hQ : ∀ x u, Q x u = true → x.2.t ∈ TS ∧ qu x.2.t u.2 = true ∧ idxP (x, u) = i)
    (hle : ∀ x u, Q x u = true → x.2.v ≤ u.2.v) : ∀ (gs : List Grp) (bd : ℕ) (Us : List PE),
    GOk gs bd → cnt Q (allE gs) (allE gs ++ Us) ≤ (trips gs Us).countP fun z => idxP z == i
  | [], _, _, _ => by simp [cnt, allE]
  | g :: gs, bd, Us, hg => by
    have ih := cnt_le_trips hQ hle gs g.1 (gE g ++ Us) hg.tail
    have hh := cnt_le_trip hQ (gE g) (gE g ++ Us)
    rw [trips, List.countP_append]
    refine le_trans (le_of_eq ?_) (Nat.add_le_add hh ih)
    simp only [allE, List.flatMap_cons, cnt, List.map_append, List.sum_append]
    congr 1
    · congr 1
      apply List.map_congr_left; intro x hx
      have h0 : (gs.flatMap gE).countP (Q x) = 0 := by
        rw [List.countP_eq_zero]
        intro u hu hq
        have h1 := (hg.head_mem hx).2.2.2.1
        have h2 := (hg.tail.mem u hu).2.2.2
        have := hle x u hq
        omega
      simp only [List.countP_append, h0, Nat.add_zero]
    · congr 1
      apply List.map_congr_left; intro x _
      simp only [List.countP_append]
      omega

theorem sum_filter_map {α : Type*} (P : α → Bool) (f : α → ℕ) : ∀ l : List α,
    ((l.filter P).map f).sum = (l.map fun a => if P a = true then f a else 0).sum
  | [] => rfl
  | a :: l => by cases h : P a <;> simp [h, sum_filter_map P f l]

theorem card_dvd (xs us : List ℕ) (hxs : xs.Nodup) (hus : us.Nodup) :
    ((xs.toFinset ×ˢ us.toFinset).filter fun q : ℕ × ℕ => q.1 ∣ q.2).card =
      (xs.map fun x => us.countP fun u => decide (x ∣ u)).sum := by
  rw [Finset.card_filter, Finset.sum_product, List.sum_toFinset _ hxs]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [← Finset.card_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hus.filter fun u => decide (x ∣ u))]
  congr 1
  ext u; simp

/-- **The pairs with `x ∣ u`** of two pieces number at most a digit of `go`. -/
theorem bad_le {gs : List Grp} (hg : GOk gs (2 ^ 64)) (hn : (allE gs).length * (allE gs).length < B)
    {h L1 g Lu : ℕ} (hh : h < 3) (hg3 : g < 3) (h1 : 1 ≤ L1) (h8 : L1 < 8) (h1' : 1 ≤ Lu)
    (h8' : Lu < 8) :
    (((vs gs h L1 qX).toFinset ×ˢ (vs gs g Lu qU).toFinset).filter fun q => q.1 ∣ q.2).card ≤
      go gs (TS.map fun _ => 0) / B ^ (147 * h + 49 * g + 7 * (7 - Lu) + (7 - L1)) % B := by
  have hz : (TS.map fun _ => 0) = TS.map fun t => uS t [] := rfl
  rw [hz, go_eq gs [] hg.valid, dig B_pos (n := 441)]
  · rw [card_dvd _ _ (vs_nodup hg _ _ _) (vs_nodup hg _ _ _)]
    set Q : PE → PE → Bool := fun x u => (x.1 == h && (x.2.L == L1 && qX x.2)) &&
      (decide (x.2.v ∣ u.2.v) && (u.1 == g && (u.2.L == Lu && qU u.2))) with hQd
    have hQs : ∀ x u, Q x u = true → x.1 = h ∧ x.2.L = L1 ∧ x.2.t ∈ TS ∧ x.2.v ∣ u.2.v ∧ u.1 = g ∧
        u.2.L = Lu ∧ 2 ≤ u.2.v := by
      intro x u hq
      simp only [hQd, qX, qU, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.ble_eq] at hq
      tauto
    set i := 147 * h + 49 * g + 7 * (7 - Lu) + (7 - L1) with hi
    -- every such pair is one of `go`'s: the tag of `x` divides `x`, so `u`
    have key := cnt_le_trips (Q := fun x u => Q x u && decide (x.2.t ∣ x.2.v)) (i := i)
      (fun x u hq => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hQs x u hq.1
        refine ⟨a3, ?_, ?_⟩
        · simp only [qu, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
          exact ⟨Nat.mod_eq_zero_of_dvd (hq.2.trans a4), a7⟩
        · simp only [idxP, idxX, idxU, a1, a2, a5, a6]; omega)
      (fun x u hq => by
        simp only [Bool.and_eq_true] at hq
        obtain ⟨-, -, -, a4, -, -, a7⟩ := hQs x u hq.1
        exact Nat.le_of_dvd (by omega) a4) gs _ [] hg
    refine le_trans ?_ key
    have hv : vs gs h L1 qX =
        ((allE gs).filter fun p => p.1 == h && (p.2.L == L1 && qX p.2)).map (·.2.v) := rfl
    rw [cnt, hv, List.map_map, sum_filter_map, List.append_nil]
    refine List.sum_le_sum fun x hx => ?_
    split_ifs with hP
    · rw [Function.comp, vs, List.countP_map, List.countP_filter]
      have ht : x.2.t ∣ x.2.v := by
        have hq : x.2.t ∈ TS := by
          simp only [qX, Bool.and_eq_true, decide_eq_true_eq] at hP; exact hP.2.2
        exact ((hg.mem x hx).2.1.2.2.2 fun h0 => zero_not_mem_TS (h0 ▸ hq)).1
      apply le_of_eq
      apply List.countP_congr
      intro u _
      simp only [hQd, hP, ht, Function.comp, Bool.true_and, decide_true, Bool.and_true]
    · exact Nat.zero_le _
  · intro z hz
    obtain ⟨h2, h3⟩ := mem_trips hz
    rw [List.append_nil] at h3
    have := (hg.mem _ h2).1
    have := (hg.mem _ h3).1
    have := (hg.mem _ h2).2.1.1
    have := (hg.mem _ h3).2.1.1
    simp only [idxP, idxX, idxU]
    omega
  · intro i
    refine lt_of_le_of_lt (List.countP_le_length.trans (trips_length gs [])) ?_
    simpa using hn
  · omega

/-! ### The counts of the certificate -/

/-- `L`-th field of a packed count, `m` digits per length. -/
def fld (m T L : ℕ) : ℕ := T / B ^ (m * (7 - L)) % B

/-- The totals per phase, as the kernel computes them: entries, `x`, `u`, `z ≥ 73`. -/
structure Totals (gs : List Grp) (TN : ℕ) (TA TX TU TZ : List ℕ) (T : ℕ) : Prop where
  n : (gs.map fun g => (g.2.map (·.n)).sum).sum = TN
  small : TN * TN < B
  a : ∀ h < 3, tot (·.sa) h gs = TA.getD h 0
  x : ∀ h < 3, tot (fun c => c.sx.sum) h gs = TX.getD h 0
  u : ∀ h < 3, tot (fun c => c.su.headD 0) h gs = TU.getD h 0
  z : ∀ h < 3, tot (·.sz) h gs = TZ.getD h 0
  bad : go gs (TS.map fun _ => 0) = T

theorem dec_length : ∀ n N, (dec n N).length = n
  | 0, _ => rfl
  | n + 1, N => by rw [dec, List.length_cons, dec_length n]

theorem allE_length (gs : List Grp) :
    (allE gs).length = (gs.map fun g => (g.2.map (·.n)).sum).sum := by
  simp only [allE, List.length_flatMap, gE, List.length_map, Ch.E, dec_length]

theorem wsum_qx (E : List Ent) : (TS.map fun t => wsum 1 (qx t) E).sum = wsum 1 qX E := by
  induction E with
  | nil => simp [wsum]
  | cons e E ih =>
    have h1 : ∀ t, wsum 1 (qx t) (e :: E) =
        wsum 1 (qx t) E + if e.t = t then B ^ (1 * (7 - e.L)) else 0 := by
      intro t
      rw [wsum_cons]
      by_cases h : e.t = t
      · have : qx t e = true := by rw [qx, h, Nat.beq_refl]
        rw [this, Bool.cond_true, ite_eq_left h]
      · have : qx t e = false := by
          rw [Bool.eq_false_iff]; intro h2; exact h (Nat.eq_of_beq_eq_true h2)
        rw [this, Bool.cond_false, ite_eq_right h, Nat.add_zero]
    simp only [h1]
    rw [List.sum_map_add, sum_single e.t (fun _ => B ^ (1 * (7 - e.L))) TS TS_nodup, ih, wsum_cons]
    by_cases h : e.t ∈ TS <;> simp [qX, h]

theorem TS_head : ∃ l, TS = 1 :: l := ⟨TS.tail, by unfold TS; rfl⟩

theorem qu_one : qu 1 = qU := by
  funext e; simp [qu, qU, Nat.mod_one]

section counts

variable {gs : List Grp} (hg : GOk gs (2 ^ 64)) {TN : ℕ} {TA TX TU TZ : List ℕ} {T : ℕ}
  (hT : Totals gs TN TA TX TU TZ T)
include hg hT

theorem allE_small : (allE gs).length * (allE gs).length < B := by
  rw [allE_length, hT.n]; exact hT.small

theorem allE_lt : (allE gs).length < B := by
  have := allE_small hg hT
  rcases Nat.eq_zero_or_pos (allE gs).length with h | h
  · rw [h]; exact B_pos
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h) this

theorem len_a {h L : ℕ} (hh : h < 3) (h1 : 1 ≤ L) (h8 : L < 8) :
    fld 1 (TA.getD h 0) L = (vs gs h L qA).length := by
  rw [← hT.a h hh]
  exact vs_card hg one_pos (allE_lt hg hT) (fun g hG c hc => (hg.valid g hG c hc).sa) h h1 h8

theorem len_z {h L : ℕ} (hh : h < 3) (h1 : 1 ≤ L) (h8 : L < 8) :
    fld 1 (TZ.getD h 0) L = (vs gs h L qz).length := by
  rw [← hT.z h hh]
  exact vs_card hg one_pos (allE_lt hg hT) (fun g hG c hc => (hg.valid g hG c hc).sz) h h1 h8

theorem len_x {h L : ℕ} (hh : h < 3) (h1 : 1 ≤ L) (h8 : L < 8) :
    fld 1 (TX.getD h 0) L = (vs gs h L qX).length := by
  rw [← hT.x h hh]
  refine vs_card hg one_pos (allE_lt hg hT) (fun g hG c hc => ?_) h h1 h8
  rw [(hg.valid g hG c hc).sx, wsum_qx]

theorem len_u {h L : ℕ} (hh : h < 3) (h1 : 1 ≤ L) (h8 : L < 8) :
    fld 7 (TU.getD h 0) L = (vs gs h L qU).length := by
  rw [← hT.u h hh]
  refine vs_card hg (by norm_num) (allE_lt hg hT) (fun g hG c hc => ?_) h h1 h8
  obtain ⟨l, hl⟩ := TS_head
  rw [(hg.valid g hG c hc).su, hl, List.map_cons, List.headD_cons, qu_one]

theorem card_base {h h' L1 L : ℕ} (hh : h < 3) (hh' : h' < 3) (h1 : 1 ≤ L1) (h8 : L1 < 8)
    (h1' : 1 ≤ L) (h8' : L < 8) :
    ((packCert gs hg).X h L1).card * ((packCert gs hg).Z h' L).card =
      fld 1 (TX.getD h 0) L1 * fld 1 (TZ.getD h' 0) L := by
  rw [len_x hg hT hh h1 h8, len_z hg hT hh' h1' h8']
  exact congrArg₂ _ (List.toFinset_card_of_nodup (vs_nodup hg _ _ _))
    (List.toFinset_card_of_nodup (vs_nodup hg _ _ _))

theorem card_y {g L : ℕ} (hh : g < 3) (h1 : 1 ≤ L) (h8 : L < 8) :
    ((packCert gs hg).Y g L).card = 2 * fld 1 (TA.getD g 0) L := by
  rw [len_a hg hT hh h1 h8]
  show (yF gs g L).card = _
  unfold yF
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_image_of_injective _ (f := fun v : ℕ => -(v : ℤ)) (fun a c h => by simpa using h),
    List.toFinset_card_of_nodup (vs_nodup hg _ _ _)]
  · ring
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_image, List.mem_toFinset] at hy hy'
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨v', hv', hvv⟩ := hy'
    have := (vs_good hg hv).2.1
    omega

/-- Pairs without `u`: every `x`. -/
theorem card_w0 {h L1 : ℕ} (g : ℕ) (hh : h < 3) (h1 : 1 ≤ L1) (h8 : L1 < 8) :
    ((packCert gs hg).W h L1 g 0).card = fld 1 (TX.getD h 0) L1 := by
  rw [len_x hg hT hh h1 h8, ← List.toFinset_card_of_nodup (vs_nodup hg h L1 qX)]
  show (((vs gs h L1 qX).toFinset ×ˢ uF gs g 0).filter fun q => ¬ q.1 ∣ q.2).card = _
  rw [Finset.filter_true_of_mem, Finset.card_product]
  · simp [uF]
  · intro q hq
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hq
    have h2 := (vs_x hg (List.mem_toFinset.mp hx)).1
    have hu : q.2 = 1 := by simpa [uF] using hu
    rw [hu, Nat.dvd_one]; omega

/-- **Pairs with a `u`**: all but the ones `go` could not exclude. -/
theorem card_w {h L1 g Lu : ℕ} (hh : h < 3) (hg3 : g < 3) (h1 : 1 ≤ L1) (h8 : L1 < 8)
    (h1' : 1 ≤ Lu) (h8' : Lu < 8) :
    fld 1 (TX.getD h 0) L1 * fld 7 (TU.getD g 0) Lu ≤ ((packCert gs hg).W h L1 g Lu).card +
      T / B ^ (147 * h + 49 * g + 7 * (7 - Lu) + (7 - L1)) % B := by
  have hb := bad_le hg (allE_small hg hT) hh hg3 h1 h8 h1' h8'
  rw [hT.bad] at hb
  rw [len_x hg hT hh h1 h8, len_u hg hT hg3 h1' h8',
    ← List.toFinset_card_of_nodup (vs_nodup hg h L1 qX),
    ← List.toFinset_card_of_nodup (vs_nodup hg g Lu qU), ← Finset.card_product]
  have hW : (packCert gs hg).W h L1 g Lu =
      ((vs gs h L1 qX).toFinset ×ˢ (vs gs g Lu qU).toFinset).filter fun q => ¬ q.1 ∣ q.2 := by
    show ((vs gs h L1 qX).toFinset ×ˢ uF gs g Lu).filter _ = _
    rw [uF, ite_eq_right (by omega)]
  rw [hW]
  have := Finset.card_filter_add_card_filter_not
    (s := (vs gs h L1 qX).toFinset ×ˢ (vs gs g Lu qU).toFinset) (fun q => q.1 ∣ q.2)
  omega

end counts

end OrderlyFriedman.Pack
