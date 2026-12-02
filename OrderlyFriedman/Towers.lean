/-
# Brand's towers: many distinct integers from one digit string

Cut a run of the repeated pattern `p` into pieces, take from each piece one value from a
certified set (integers ≥ 2 that are not perfect powers), and stack them into a tower
`x₁ ^ x₂ ^ … ^ x_t`. Different cuttings give different integers:

* the base `x₁` of the tower and its exponent can be read back, because every integer ≥ 2 is
  `x ^ e` for exactly one `x` that is not a perfect power;
* the length of the first piece can be read back from `x₁`, because the sets of one phase are
  disjoint across lengths.

So a run of `n` digits makes at least `count h n` distinct positive integers, where `count`
is computed from the sizes of the sets alone (a small table of numbers).

Paper, Section 5.1. One difference: the paper asks the values to be "new" (not made by a shorter
piece from the same phase); all the argument uses is that the sets of one phase are disjoint.
-/
import OrderlyFriedman.Makes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic

namespace OrderlyFriedman

/-! ### Pieces of the pattern -/

/-- The piece of the repeated pattern `p` that starts at phase `h` and has length `L`. -/
def piece (p : List ℕ) (h L : ℕ) : List ℕ :=
  (List.range L).map fun i => p.getD ((h + i) % p.length) 0

/-- `c` copies of the block `S`, joined. -/
def rep (S : List ℕ) (c : ℕ) : List ℕ := (List.replicate c S).flatten

/-- A piece of length `a + c` is a piece of length `a` followed by one of length `c`, which
starts where the first one ends. -/
theorem piece_add (p : List ℕ) (h a c : ℕ) :
    piece p h (a + c) = piece p h a ++ piece p ((h + a) % p.length) c := by
  simp only [piece, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.mod_add_mod, Nat.add_assoc]

/-- The piece of phase 0 and length `|p|` is `p` itself. -/
theorem piece_self (p : List ℕ) : piece p 0 p.length = p := by
  apply List.ext_getElem (by simp [piece])
  intro i h1 h2
  simp [piece, Nat.mod_eq_of_lt h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- A run of whole copies of the pattern is a piece of phase 0. -/
theorem piece_zero_mul (p : List ℕ) (c : ℕ) : piece p 0 (p.length * c) = rep p c := by
  induction c with
  | zero => simp [piece, rep]
  | succ c ih =>
    rw [Nat.mul_succ, piece_add, ih, Nat.zero_add, Nat.mul_mod_right, piece_self]
    simp [rep, List.replicate_succ', List.flatten_append]

/-! ### The certificate and the count -/

/-- The data behind Brand's count for the pattern `p` in base `b`: for each phase `h` and length
`1 ≤ L ≤ maxLen`, a set `X h L` of values the piece makes, all at least 2, none a perfect power,
and disjoint across lengths for the same phase. `Q h L` is a lower bound for the size of
`X h L`; the count below is computed from `Q` alone. -/
structure TowerCert (b : ℕ) (p : List ℕ) where
  X : ℕ → ℕ → Finset ℕ
  Q : ℕ → ℕ → ℕ
  maxLen : ℕ
  Q_le : ∀ h L, 1 ≤ L → L ≤ maxLen → Q h L ≤ (X h L).card
  makes : ∀ h L, ∀ x ∈ X h L, Makes b (piece p h L) x
  two_le : ∀ h L, ∀ x ∈ X h L, 2 ≤ x
  not_pow : ∀ h L, ∀ x ∈ X h L, ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x
  disjoint : ∀ h L L', ∀ x ∈ X h L, x ∈ X h L' → L = L'

/-- Rows `n, n - 1, …, 0` of the layout counts, computed by dynamic programming. Row `m` lists,
for each phase `h < P`, the number of layouts of the `m` digits from phase `h` with pieces of
length 1 to `M` and `Q h L` choices for a piece of phase `h` and length `L`. Row 0 is all 1 (the
empty layout). Written with structural recursion so that the kernel can evaluate it. -/
def countTable (Q : ℕ → ℕ → ℕ) (P M : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.replicate P 1]
  | n + 1 =>
    let T := countTable Q P M n
    ((List.range P).map fun h =>
      ((List.range (min M (n + 1))).map fun i =>
        Q h (i + 1) * (T.getD i []).getD ((h + i + 1) % P) 0).sum) :: T

/-- The number of layouts of the `n` digits from phase `h`. -/
def count (Q : ℕ → ℕ → ℕ) (P M h n : ℕ) : ℕ := ((countTable Q P M n).headD []).getD h 0

theorem list_sum_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Entry `i` of the table for `n` is the row for `n - i`. -/
theorem countTable_getD (Q : ℕ → ℕ → ℕ) (P M : ℕ) :
    ∀ n i, i ≤ n → (countTable Q P M n).getD i [] = (countTable Q P M (n - i)).headD []
  | 0, 0, _ => by simp [countTable]
  | n + 1, 0, _ => by simp [countTable]
  | n + 1, i + 1, h => by
    rw [Nat.add_sub_add_right, ← countTable_getD Q P M n i (by omega), countTable.eq_2]
    simp

theorem count_zero (Q : ℕ → ℕ → ℕ) {P : ℕ} (M : ℕ) {h : ℕ} (hh : h < P) :
    count Q P M h 0 = 1 := by
  simp [count, countTable, List.getD_eq_getElem?_getD, hh]

/-- The recursion behind `count`: choose the length `i + 1` of the first piece and its value. -/
theorem count_succ (Q : ℕ → ℕ → ℕ) {P : ℕ} (M : ℕ) {h : ℕ} (hh : h < P) (n : ℕ) :
    count Q P M h (n + 1) = ∑ i ∈ Finset.range (min M (n + 1)),
      Q h (i + 1) * count Q P M ((h + i + 1) % P) (n - i) := by
  rw [count, countTable.eq_2]
  simp only [List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hh, Option.map_some, Option.getD_some]
  rw [list_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simp only [Finset.mem_range] at hi; omega
  rw [count, ← countTable_getD Q P M n i hi']
  simp only [List.getD_eq_getElem?_getD]

/-- Layouts concatenate: when the first `n₁` digits end on phase 0, layouts of the first part and
of the rest combine. -/
theorem count_mul_le (Q : ℕ → ℕ → ℕ) {P : ℕ} (hP : 0 < P) (M : ℕ) {h : ℕ} (hh : h < P)
    (n₁ n₂ : ℕ) (hend : (h + n₁) % P = 0) :
    count Q P M h n₁ * count Q P M 0 n₂ ≤ count Q P M h (n₁ + n₂) := by
  induction n₁ using Nat.strong_induction_on generalizing h with
  | _ n₁ ih =>
  rcases n₁ with _ | m
  · have h0 : h = 0 := by rwa [Nat.add_zero, Nat.mod_eq_of_lt hh] at hend
    subst h0
    rw [count_zero Q M hP, one_mul, Nat.zero_add]
  · rw [show m + 1 + n₂ = (m + n₂) + 1 by omega, count_succ Q M hh, count_succ Q M hh,
      Finset.sum_mul]
    calc ∑ i ∈ Finset.range (min M (m + 1)),
          Q h (i + 1) * count Q P M ((h + i + 1) % P) (m - i) * count Q P M 0 n₂
        ≤ ∑ i ∈ Finset.range (min M (m + 1)),
          Q h (i + 1) * count Q P M ((h + i + 1) % P) (m + n₂ - i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ m := by simp only [Finset.mem_range] at hi; omega
          rw [mul_assoc]
          apply Nat.mul_le_mul_left
          have hend' : ((h + i + 1) % P + (m - i)) % P = 0 := by
            rw [Nat.mod_add_mod, show h + i + 1 + (m - i) = h + (m + 1) by omega]
            exact hend
          have := ih (m - i) (by omega) (Nat.mod_lt _ hP) hend'
          rwa [show m - i + n₂ = m + n₂ - i by omega] at this
      _ ≤ ∑ i ∈ Finset.range (min M (m + n₂ + 1)),
          Q h (i + 1) * count Q P M ((h + i + 1) % P) (m + n₂ - i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i
            simp only [Finset.mem_range]
            omega
          · intros
            exact Nat.zero_le _

/-! ### Reading a tower back -/

/-- Every integer ≥ 2 is `x ^ e` for one `x` that is not a perfect power: if `x ^ e = x' ^ e'`
with `x, x'` not perfect powers and `e, e' ≥ 1`, then `x = x'` and `e = e'`. -/
theorem pow_inj_of_not_pow {x x' e e' : ℕ}
    (hxp : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x) (hxp' : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x')
    (he : 1 ≤ e) (he' : 1 ≤ e') (h : x ^ e = x' ^ e') : x = x' ∧ e = e' := by
  obtain ⟨c, hc, hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : e ≠ 0)) h
  have hg : 0 < Nat.gcd e e' := Nat.gcd_pos_of_pos_left _ (by omega)
  have hge := Nat.gcd_dvd_left e e'
  have hge' := Nat.gcd_dvd_right e e'
  have h1 : e' / Nat.gcd e e' = 1 := by
    have hpos : 0 < e' / Nat.gcd e e' := Nat.div_pos (Nat.le_of_dvd (by omega) hge') hg
    by_contra hne
    exact hxp c _ (by omega) hc.symm
  have h2 : e / Nat.gcd e e' = 1 := by
    have hpos : 0 < e / Nat.gcd e e' := Nat.div_pos (Nat.le_of_dvd (by omega) hge) hg
    by_contra hne
    exact hxp' c _ (by omega) hc'.symm
  refine ⟨by rw [hc, hc', h1, h2], ?_⟩
  have k1 := Nat.div_mul_cancel hge
  have k2 := Nat.div_mul_cancel hge'
  rw [h2] at k1
  rw [h1] at k2
  omega

/-! ### The towers -/

/-- The towers of the layouts of the `n` digits from phase `h`. The empty layout gives `{1}`, so
that a last piece `x` reads `x ^ 1`. -/
def TowerCert.towers {b : ℕ} {p : List ℕ} (C : TowerCert b p) : ℕ → ℕ → Finset ℕ
  | _, 0 => {1}
  | h, n + 1 => (Finset.range (min C.maxLen (n + 1))).biUnion fun i =>
      (C.X h (i + 1)).biUnion fun x =>
        (C.towers ((h + i + 1) % p.length) (n - i)).image (x ^ ·)
termination_by _ n => n
decreasing_by omega

theorem TowerCert.mem_towers_succ {b : ℕ} {p : List ℕ} (C : TowerCert b p) {h n t : ℕ} :
    t ∈ C.towers h (n + 1) ↔ ∃ i < min C.maxLen (n + 1), ∃ x ∈ C.X h (i + 1),
      ∃ s ∈ C.towers ((h + i + 1) % p.length) (n - i), x ^ s = t := by
  rw [TowerCert.towers]
  simp

/-- What the towers are: positive, `1` for the empty layout, and otherwise at least 2 and made
by the digits. -/
theorem TowerCert.towers_spec {b : ℕ} {p : List ℕ} (C : TowerCert b p) (n : ℕ) :
    ∀ h, ∀ t ∈ C.towers h n, 1 ≤ t ∧ (n = 0 → t = 1) ∧
      (1 ≤ n → 2 ≤ t ∧ Makes b (piece p h n) t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h t ht
  rcases n with _ | n
  · rw [TowerCert.towers, Finset.mem_singleton] at ht
    simp [ht]
  obtain ⟨i, hi, x, hx, s, hs, rfl⟩ := C.mem_towers_succ.mp ht
  have hx2 := C.two_le h (i + 1) x hx
  obtain ⟨hs1, hs0, hsm⟩ := ih (n - i) (by omega) _ s hs
  have ht2 : 2 ≤ x ^ s := le_trans hx2 (Nat.le_self_pow (by omega) x)
  refine ⟨by omega, by omega, fun _ => ⟨ht2, ?_⟩⟩
  by_cases hni : n - i = 0
  · have hin : i = n := by omega
    subst hin
    rw [hs0 hni, pow_one]
    exact C.makes h (i + 1) x hx
  · have hm := (C.makes h (i + 1) x hx).pow (hsm (by omega)).2 (Or.inl (by positivity))
    have hlen : n + 1 = (i + 1) + (n - i) := by omega
    rw [hlen, piece_add, show h + (i + 1) = h + i + 1 by omega]
    exact_mod_cast hm

/-- The count is a lower bound for the number of distinct towers. -/
theorem TowerCert.count_le_card {b : ℕ} {p : List ℕ} (C : TowerCert b p) (hP : 0 < p.length)
    (n : ℕ) : ∀ h, h < p.length → count C.Q p.length C.maxLen h n ≤ (C.towers h n).card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h hh
  rcases n with _ | n
  · rw [count_zero _ _ hh, TowerCert.towers]
    simp
  set m := min C.maxLen (n + 1)
  let h' : ℕ → ℕ := fun i => (h + i + 1) % p.length
  -- the layouts, as (length of the first piece - 1, its value, the tower of the rest)
  let S := (Finset.range m).sigma fun i => C.X h (i + 1) ×ˢ C.towers (h' i) (n - i)
  have hS : S.card = ∑ i ∈ Finset.range m, (C.X h (i + 1)).card * (C.towers (h' i) (n - i)).card :=
    by simp [S, Finset.card_sigma, Finset.card_product]
  have hinj : S.card ≤ (C.towers h (n + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => q.2.1 ^ q.2.2)
    · intro q hq
      simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
        Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq
      exact C.mem_towers_succ.mpr ⟨q.1, hq.1, q.2.1, hq.2.1, q.2.2, hq.2.2, rfl⟩
    · rintro ⟨i, x, s⟩ hq ⟨i', x', s'⟩ hq' heq
      simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
        Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq hq'
      simp only at heq
      have hs1 := (C.towers_spec (n - i) _ s hq.2.2).1
      have hs1' := (C.towers_spec (n - i') _ s' hq'.2.2).1
      obtain ⟨rfl, rfl⟩ := pow_inj_of_not_pow (C.not_pow h _ x hq.2.1)
        (C.not_pow h _ x' hq'.2.1) hs1 hs1' heq
      have hii : i + 1 = i' + 1 := C.disjoint h _ _ x hq.2.1 hq'.2.1
      obtain rfl : i = i' := by omega
      rfl
  rw [count_succ _ _ hh]
  refine le_trans ?_ (hS ▸ hinj)
  apply Finset.sum_le_sum
  intro i hi
  simp only [Finset.mem_range] at hi
  apply Nat.mul_le_mul
  · exact C.Q_le h (i + 1) (by omega) (by omega)
  · exact ih (n - i) (by omega) _ (Nat.mod_lt _ hP)

/-- Brand's lemma, counting form: the `n` digits from phase `h` make at least `count h n`
distinct integers, all at least 2. -/
theorem TowerCert.exists_values {b : ℕ} {p : List ℕ} (C : TowerCert b p) (hP : 0 < p.length)
    {h : ℕ} (hh : h < p.length) {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : Finset ℕ, count C.Q p.length C.maxLen h n ≤ T.card ∧
      ∀ t ∈ T, 2 ≤ t ∧ Makes b (piece p h n) t :=
  ⟨C.towers h n, C.count_le_card hP n h hh, fun t ht => (C.towers_spec n h t ht).2.2 hn⟩

end OrderlyFriedman
