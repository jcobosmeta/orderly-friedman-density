/-
# From many positions to density 1

Fix a window `w` of `m` digits and a set `K` of positions. Suppose every number whose digits read
`x · w · t`, with `x` nonempty and `t` exactly `k` digits for some `k ∈ K`, has the property `P`.
If `K` is large next to `m b^(m+1)` (up to the factor `ε`), then all but a share of about `ε` of
the numbers have `P`. If this holds for every `ε > 0`, then `P` has density 1.

The proof (paper, Lemma 3.2) is a count of digit strings, with no probability:

1. One residue class mod `m` holds at least `|K| / m` of the positions (`exists_residue_class`).
   Positions `r + m i` in it cut the digits of `N / b^r` into base-`b^m` digits, one per window,
   so the windows don't overlap.
2. Below `b^D`, the numbers whose `s` windows all miss `w` number `b^D (1 - b^(-m))^s`
   (`card_avoid`, one base-`b^m` digit at a time), at most `b^D b^m / s` (`pow_mul_le`,
   Bernoulli's inequality).
3. A number with more than `k + m` digits whose window at `k` is `w` reads `x · w · t`
   (`digits_of_window`). So below `X` the numbers without `P` are the short ones (fewer than
   `max K + m` digits) and those whose windows all miss: at most `b^(max K + m) + ε X / 2`,
   taking `D` with `X ≤ b^D ≤ b X`.
-/
import OrderlyFriedman.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log

namespace OrderlyFriedman
open Finset Filter Topology

/-! ### Step 1: one residue class holds a share `1/m` of the positions -/

theorem exists_residue_class (K : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ r < m, K.card ≤ m * (K.filter (· % m = r)).card := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hsum : K.card = ∑ r ∈ range m, (K.filter (· % m = r)).card :=
    card_eq_sum_card_fiberwise (fun k _ => mem_range.mpr (Nat.mod_lt k hm))
  have hlt : ∑ r ∈ range m, m * (K.filter (· % m = r)).card < ∑ _r ∈ range m, K.card :=
    sum_lt_sum_of_nonempty ⟨0, by simp [hm]⟩ (fun r hr => hcon r (mem_range.mp hr))
  rw [← mul_sum, ← hsum, sum_const, card_range, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-! ### Step 2: counting the numbers whose windows all miss -/

/-- Below `B^E · T`, the numbers whose base-`B` digits at the positions `I` all differ from
`W < B` number at most `T (B - 1)^|I| B^(E - |I|)` (written without the subtraction). -/
theorem card_avoid {B W T : ℕ} (hW : W < B) :
    ∀ (E : ℕ) (I : Finset ℕ), I ⊆ range E →
      ((range (B ^ E * T)).filter (fun n => ∀ i ∈ I, n / B ^ i % B ≠ W)).card * B ^ I.card ≤
        T * (B - 1) ^ I.card * B ^ E := by
  have hB : 0 < B := by omega
  intro E
  induction E with
  | zero =>
    intro I hI
    have : I = ∅ := by simpa using hI
    subst this
    simp only [pow_zero, one_mul, Finset.card_empty, mul_one]
    exact (card_filter_le _ _).trans (by simp)
  | succ E ih =>
    intro I hI
    -- the positions after the lowest digit, shifted down by one
    set I' := (I.filter (1 ≤ ·)).image (· - 1) with hI'def
    have hI'card : I'.card = (I.filter (1 ≤ ·)).card := by
      apply card_image_of_injOn
      intro i hi i' hi' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hi hi'
      simp only at h
      omega
    have hI'sub : I' ⊆ range E := by
      intro i hi
      simp only [hI'def, mem_image, mem_filter] at hi
      obtain ⟨i', ⟨hi', h1⟩, rfl⟩ := hi
      have := mem_range.mp (hI hi')
      exact mem_range.mpr (by omega)
    set A := (range B).filter (fun d => 0 ∈ I → d ≠ W) with hAdef
    set G' := (range (B ^ E * T)).filter (fun n => ∀ i ∈ I', n / B ^ i % B ≠ W) with hG'def
    -- split off the lowest digit
    have hsplit : ((range (B ^ (E + 1) * T)).filter
        (fun n => ∀ i ∈ I, n / B ^ i % B ≠ W)).card ≤ A.card * G'.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun n => (n % B, n / B))
      · intro n hn
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
        simp only [coe_product, Set.mem_prod, hAdef, hG'def, coe_filter, mem_range,
          Set.mem_ofPred_eq]
        refine ⟨⟨Nat.mod_lt n hB, fun h0 => by simpa using hn.2 0 h0⟩, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hB]
          calc n < B ^ (E + 1) * T := hn.1
            _ = B ^ E * T * B := by ring
        · intro i hi
          simp only [hI'def, mem_image, mem_filter] at hi
          obtain ⟨i', ⟨hi', h1⟩, rfl⟩ := hi
          have := hn.2 i' hi'
          rwa [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel h1]
      · intro n _ n' _ h
        simp only [Prod.mk.injEq] at h
        rw [← Nat.mod_add_div n B, ← Nat.mod_add_div n' B, h.1, h.2]
    have hG' := ih I' hI'sub
    by_cases h0 : 0 ∈ I
    · -- the lowest digit is a window: `B - 1` choices for it
      have hA : A.card = B - 1 := by
        have : A = (range B).erase W := by
          ext d
          simp [hAdef, h0, and_comm]
        rw [this, card_erase_of_mem (mem_range.mpr hW), card_range]
      have hc : (I.filter (1 ≤ ·)).card + 1 = I.card := by
        have : I.filter (1 ≤ ·) = I.erase 0 := by
          ext i
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2, by omega⟩
        rw [this, card_erase_of_mem h0]
        have := card_pos.mpr ⟨0, h0⟩
        omega
      rw [← hc, hI'card.symm]
      calc _ * B ^ (I'.card + 1) ≤ A.card * G'.card * B ^ (I'.card + 1) :=
            Nat.mul_le_mul_right _ hsplit
        _ = (B - 1) * (G'.card * B ^ I'.card) * B := by rw [hA]; ring
        _ ≤ (B - 1) * (T * (B - 1) ^ I'.card * B ^ E) * B := by gcongr
        _ = T * (B - 1) ^ (I'.card + 1) * B ^ (E + 1) := by ring
    · -- the lowest digit is free: `B` choices
      have hA : A.card = B := by simp [hAdef, h0]
      have hc : (I.filter (1 ≤ ·)) = I := by
        ext i
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hi
        by_contra h
        exact h0 (by rwa [show i = 0 by omega] at hi)
      rw [hc] at hI'card
      rw [← hI'card]
      calc _ * B ^ I'.card ≤ A.card * G'.card * B ^ I'.card := Nat.mul_le_mul_right _ hsplit
        _ = B * (G'.card * B ^ I'.card) := by rw [hA]; ring
        _ ≤ B * (T * (B - 1) ^ I'.card * B ^ E) := by gcongr
        _ = T * (B - 1) ^ I'.card * B ^ (E + 1) := by ring

/-- Bernoulli: `(1 - 1/B)^s ≤ B / s`, written as `((B - 1)/B)^s · s ≤ B`. -/
theorem pow_mul_le {B : ℝ} (hB : 1 ≤ B) (s : ℕ) : ((B - 1) / B) ^ s * s ≤ B := by
  have hB0 : 0 < B := by linarith
  set q := 1 / B with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hB0]; exact hB
  have hsub : (B - 1) / B = 1 - q := by rw [hq]; field_simp
  rw [hsub]
  have h1 : 1 + s * q ≤ (1 + q) ^ s := one_add_mul_le_pow (by linarith) s
  have h2 : (1 - q) ^ s * (1 + q) ^ s ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - q) ^ s := pow_nonneg (by linarith) s
  have h4 : (1 - q) ^ s * s * q ≤ 1 := by nlinarith
  have h5 : q * B = 1 := by rw [hq]; field_simp
  nlinarith

/-! ### Step 3: a matching window reads `x · w · t` -/

/-- The `k` lowest digits of `T`, least significant first, with leading zeros. -/
def padDigits (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, T => T % b :: padDigits b k (T / b)

theorem length_padDigits (b k T : ℕ) : (padDigits b k T).length = k := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih => simp [padDigits, ih]

theorem padDigits_lt {b : ℕ} (hb : 0 < b) (k T : ℕ) : ∀ d ∈ padDigits b k T, d < b := by
  induction k generalizing T with
  | zero => simp [padDigits]
  | succ k ih =>
    intro d hd
    simp only [padDigits, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ hb
    · exact ih _ d hd

theorem ofDigits_padDigits (b k T : ℕ) : Nat.ofDigits b (padDigits b k T) = T % b ^ k := by
  induction k generalizing T with
  | zero => simp [padDigits, Nat.mod_one]
  | succ k ih =>
    rw [padDigits, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

/-- A number with more than `k + m` digits whose `m` digits ending `k` from the right spell `w`
reads `x · w · t`, with `x` nonempty and `t` of length `k`. -/
theorem digits_of_window {b : ℕ} (hb : 2 ≤ b) {w : List ℕ} (hw : ∀ d ∈ w, d < b) {k N : ℕ}
    (hN : b ^ (k + w.length) ≤ N) (hwin : N / b ^ k % b ^ w.length = Expr.chunkValue b w) :
    ∃ x t : List ℕ, x ≠ [] ∧ t.length = k ∧ (Nat.digits b N).reverse = x ++ w ++ t := by
  set m := w.length
  set A := N / b ^ (k + m) with hAdef
  have hbpos : 0 < b ^ (k + m) := pow_pos (by omega) _
  have hA : A ≠ 0 := by
    rw [hAdef]
    exact (Nat.div_pos hN hbpos).ne'
  set L := padDigits b k N ++ (w.reverse ++ Nat.digits b A) with hL
  have hval : Nat.ofDigits b L = N := by
    rw [hL, Nat.ofDigits_append, Nat.ofDigits_append, ofDigits_padDigits, length_padDigits,
      List.length_reverse, Nat.ofDigits_digits]
    have h1 := Nat.mod_add_div N (b ^ k)
    have h2 := Nat.mod_add_div (N / b ^ k) (b ^ m)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
    have hw' : Nat.ofDigits b w.reverse = Expr.chunkValue b w := rfl
    rw [hw', ← hwin]
    rw [← hAdef] at h2
    calc N % b ^ k + b ^ k * (N / b ^ k % b ^ m + b ^ m * A)
        = N % b ^ k + b ^ k * (N / b ^ k) := by rw [h2]
      _ = N := h1
  have hdA : Nat.digits b A ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hA
  have hdig : Nat.digits b N = L := by
    rw [← hval]
    apply Nat.digits_ofDigits b (by omega)
    · intro d hd
      simp only [hL, List.mem_append, List.mem_reverse] at hd
      rcases hd with hd | hd | hd
      · exact padDigits_lt (by omega) k N d hd
      · exact hw d hd
      · exact Nat.digits_lt_base (by omega) hd
    · intro hne
      simp only [hL]
      rw [List.getLast_append_of_ne_nil _ (by simp [hdA]),
        List.getLast_append_of_ne_nil _ hdA]
      exact Nat.getLast_digit_ne_zero b hA
  refine ⟨(Nat.digits b A).reverse, (padDigits b k N).reverse, by simpa using hdA,
    by simp [length_padDigits], ?_⟩
  rw [hdig, hL]
  simp [List.reverse_append, List.append_assoc]

/-! ### Assembling the limit -/

/-- Density 1 from windows: `w` must be a nonempty string of base-`b` digits. -/
theorem hasDensityOne_of_windows {b : ℕ} (hb : 2 ≤ b) {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (w : List ℕ) (K : Finset ℕ),
      w ≠ [] ∧ (∀ d ∈ w, d < b) ∧
      (b : ℝ) ^ (w.length + 1) * w.length ≤ ε * K.card ∧
      ∀ k ∈ K, ∀ (x t : List ℕ) (N : ℕ), x ≠ [] → t.length = k →
        (Nat.digits b N).reverse = x ++ w ++ t → P N) :
    HasDensityOne P := by
  classical
  rw [HasDensityOne, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, K, hw0, hwb, hineq, hP⟩ := h (ε / 4) (by positivity)
  set m := w.length with hmdef
  have hm : 0 < m := List.length_pos_iff.mpr hw0
  set B := b ^ m with hBdef
  set W := Expr.chunkValue b w with hWdef
  have hb1 : 1 < b := by omega
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb1
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hWB : W < B := by
    have := Nat.ofDigits_lt_base_pow_length hb1 (l := w.reverse) (by simpa using hwb)
    simpa [hWdef, Expr.chunkValue] using this
  have hKpos : 0 < K.card := by
    by_contra hK
    have hK0 : K.card = 0 := by omega
    rw [hK0] at hineq
    have : (0 : ℝ) < (b : ℝ) ^ (m + 1) * m := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    simp at hineq
    linarith
  -- step 1: one residue class
  obtain ⟨r, hr, hKr⟩ := exists_residue_class K hm
  set K' := K.filter (· % m = r) with hK'def
  set I := K'.image (· / m) with hIdef
  have hIcard : I.card = K'.card := by
    apply card_image_of_injOn
    intro k hk k' hk' hkk
    simp only [hK'def, coe_filter, Set.mem_ofPred_eq] at hk hk'
    simp only at hkk
    rw [← Nat.mod_add_div k m, ← Nat.mod_add_div k' m, hk.2, hk'.2, hkk]
  set s := I.card with hsdef
  have hs : K.card ≤ m * s := by rw [hIcard]; exact hKr
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    rw [this] at hs
    omega
  set κ := K.sup id with hκdef
  have hkκ : ∀ k ∈ K, k ≤ κ := fun k hk => le_sup (f := id) hk
  -- the threshold
  set X0 := max (b ^ (κ + m)) (⌈4 * (b : ℝ) ^ (κ + m) / ε⌉₊ + 1) with hX0
  refine ⟨X0, fun X hX => ?_⟩
  have hXbig : b ^ (κ + m) ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (pow_pos (by omega) _) hXbig
  have hXR : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hXceil : 4 * (b : ℝ) ^ (κ + m) / ε < X := by
    have h1 : (⌈4 * (b : ℝ) ^ (κ + m) / ε⌉₊ + 1 : ℕ) ≤ X := le_trans (le_max_right _ _) hX
    have h2 := Nat.le_ceil (4 * (b : ℝ) ^ (κ + m) / ε)
    have h3 : ((⌈4 * (b : ℝ) ^ (κ + m) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast h1
    push_cast at h3
    linarith
  -- the number of digits
  set D := Nat.log b X + 1 with hDdef
  have hXD : X < b ^ D := Nat.lt_pow_succ_log_self hb1 X
  have hDX : b ^ D ≤ b * X := by
    rw [hDdef, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self b hXpos.ne')
  have hκD : κ + m < D := by
    have := Nat.le_log_of_pow_le hb1 hXbig
    omega
  set E := (D - r) / m with hEdef
  set ρ := (D - r) % m with hρdef
  have hDsplit : D = r + m * E + ρ := by
    have := Nat.mod_add_div (D - r) m
    rw [← hEdef, ← hρdef] at this
    omega
  -- the numbers without P are short, or have every window missing
  set G := (range (b ^ D)).filter (fun N => ∀ k ∈ K', N / b ^ k % B ≠ W) with hGdef
  have hbad : (range X).filter (fun n => ¬ P n) ⊆ range (b ^ (κ + m)) ∪ G := by
    intro N hN
    simp only [mem_filter, mem_range] at hN
    by_cases hshort : N < b ^ (κ + m)
    · exact mem_union_left _ (mem_range.mpr hshort)
    · apply mem_union_right
      simp only [hGdef, mem_filter, mem_range]
      refine ⟨hN.1.trans hXD, fun k hk hwin => hN.2 ?_⟩
      have hkK : k ∈ K := (mem_filter.mp hk).1
      have hpow : b ^ (k + m) ≤ b ^ (κ + m) :=
        Nat.pow_le_pow_right (by omega) (by have := hkκ k hkK; omega)
      have hlong : b ^ (k + m) ≤ N := le_trans hpow (Nat.le_of_not_lt hshort)
      obtain ⟨x, t, hx, ht, hd⟩ := digits_of_window hb hwb hlong hwin
      exact hP k hkK x t N hx ht hd
  -- G, through the base-B digits of N / b^r
  set G' := (range (B ^ E * b ^ ρ)).filter (fun n => ∀ i ∈ I, n / B ^ i % B ≠ W) with hG'def
  have hGG' : G.card ≤ b ^ r * G'.card := by
    rw [← card_range (b ^ r), ← card_product]
    apply card_le_card_of_injOn (fun N => (N % b ^ r, N / b ^ r))
    · intro N hN
      simp only [hGdef, coe_filter, mem_range, Set.mem_ofPred_eq] at hN
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, hG'def, coe_filter,
        mem_range, Set.mem_ofPred_eq]
      refine ⟨Nat.mod_lt _ (pow_pos (by omega) _), ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
        calc N < b ^ D := hN.1
          _ = B ^ E * b ^ ρ * b ^ r := by rw [hDsplit, hBdef, pow_add, pow_add, ← pow_mul]; ring
      · intro i hi
        simp only [hIdef, mem_image] at hi
        obtain ⟨k, hk, rfl⟩ := hi
        have hkr : k % m = r := (mem_filter.mp hk).2
        have := hN.2 k hk
        rwa [Nat.div_div_eq_div_mul, hBdef, ← pow_mul, ← pow_add,
          show r + m * (k / m) = k by rw [← hkr]; exact Nat.mod_add_div k m]
    · intro N _ N' _ hNN
      simp only [Prod.mk.injEq] at hNN
      rw [← Nat.mod_add_div N (b ^ r), ← Nat.mod_add_div N' (b ^ r), hNN.1, hNN.2]
  have hIE : I ⊆ range E := by
    intro i hi
    simp only [hIdef, mem_image] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    have hkr : k % m = r := (mem_filter.mp hk).2
    have hk' := hkκ k (mem_filter.mp hk).1
    have hkm := Nat.mod_add_div k m
    rw [hkr] at hkm
    -- r + m (k / m) + m ≤ κ + m < D = r + m E + ρ, and ρ < m
    have hρ : ρ < m := Nat.mod_lt _ hm
    have h1 : m * (k / m + 1) < m * (E + 1) := by
      have : m * (k / m + 1) = r + m * (k / m) + m - r := by
        rw [Nat.mul_succ]; omega
      rw [this, Nat.mul_succ]
      omega
    exact mem_range.mpr (by have := Nat.lt_of_mul_lt_mul_left h1; omega)
  have hG'card := card_avoid (T := b ^ ρ) hWB E I hIE
  -- in the reals
  have hcount : (((range X).filter (fun n => ¬ P n)).card : ℝ) ≤ ε / 2 * X := by
    have h1 : (((range X).filter (fun n => ¬ P n)).card : ℝ) ≤ b ^ (κ + m) + G.card := by
      have := (card_le_card hbad).trans (card_union_le _ _)
      rw [card_range] at this
      exact_mod_cast this
    have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have hBpos : (0 : ℝ) < B := by linarith
    have h2 : (G.card : ℝ) * B ^ s ≤ b ^ r * b ^ ρ * (B - 1) ^ s * B ^ E := by
      have : (G.card * B ^ s : ℕ) ≤ b ^ r * (b ^ ρ * (B - 1) ^ s * B ^ E) :=
        calc G.card * B ^ s ≤ b ^ r * G'.card * B ^ s := Nat.mul_le_mul_right _ hGG'
          _ = b ^ r * (G'.card * B ^ s) := by ring
          _ ≤ b ^ r * (b ^ ρ * (B - 1) ^ s * B ^ E) := Nat.mul_le_mul_left _ hG'card
      have h' : ((G.card * B ^ s : ℕ) : ℝ) ≤ ((b ^ r * (b ^ ρ * (B - 1) ^ s * B ^ E) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast [Nat.cast_sub hB1] at h'
      linarith
    have hbD : (b : ℝ) ^ r * b ^ ρ * B ^ E = b ^ D := by
      rw [hDsplit, hBdef]; push_cast; rw [pow_add, pow_add, ← pow_mul]; ring
    have h3 : (G.card : ℝ) ≤ b ^ D * (((B - 1) / B) ^ s) := by
      rw [div_pow, ← hbD]
      have hBs : (0 : ℝ) < (B : ℝ) ^ s := by positivity
      rw [show (b : ℝ) ^ r * b ^ ρ * B ^ E * ((B - 1) ^ s / B ^ s) =
        b ^ r * b ^ ρ * (B - 1) ^ s * B ^ E / B ^ s by ring]
      rw [le_div_iff₀ hBs]
      exact h2
    have h4 := pow_mul_le hBR s
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have h5 : (((B : ℝ) - 1) / B) ^ s ≤ B / s := by
      rw [le_div_iff₀ (by linarith)]
      exact h4
    have hKR : (K.card : ℝ) ≤ m * s := by exact_mod_cast hs
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hKR0 : (0 : ℝ) < K.card := by exact_mod_cast hKpos
    -- b^(m+1) m ≤ (ε/4) |K|, so b B / s ≤ b B m / |K| ≤ ε / 4
    have h6 : (b : ℝ) * B / s ≤ ε / 4 := by
      have hbm : (b : ℝ) * B = b ^ (m + 1) := by rw [hBdef]; push_cast; ring
      rw [div_le_iff₀ (by linarith), hbm]
      have : (b : ℝ) ^ (m + 1) * m ≤ ε / 4 * (m * s) :=
        hineq.trans (by gcongr)
      nlinarith
    have hbDX : (b : ℝ) ^ D ≤ b * X := by exact_mod_cast hDX
    have h7 : (G.card : ℝ) ≤ ε / 4 * X := by
      calc (G.card : ℝ) ≤ b ^ D * (((B - 1) / B) ^ s) := h3
        _ ≤ (b * X) * (B / s) := by
            apply mul_le_mul hbDX h5 (by positivity) (by positivity)
        _ = (b * B / s) * X := by ring
        _ ≤ ε / 4 * X := by gcongr
    have h8 : (b : ℝ) ^ (κ + m) ≤ ε / 4 * X := by
      rw [div_lt_iff₀ hε] at hXceil
      linarith
    linarith
  -- the share with P is within ε/2 of 1
  have hsplitX := card_filter_add_card_filter_not (s := range X) P
  rw [card_range] at hsplitX
  have hgood : ((range X).filter P).card = X - ((range X).filter (fun n => ¬ P n)).card := by
    omega
  have hle : ((range X).filter (fun n => ¬ P n)).card ≤ X := by omega
  rw [Real.dist_eq, hgood, Nat.cast_sub hle, sub_div, div_self hXR.ne']
  rw [show (1 : ℝ) - _ / X - 1 = -(((range X).filter (fun n => ¬ P n)).card / X) by ring,
    abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ hXR]
  have := mul_pos hε hXR
  linarith

end OrderlyFriedman
