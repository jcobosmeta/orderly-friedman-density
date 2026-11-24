/-
# Checking a nested certificate's numbers

The kernel-side checks for `NestSlots`: the one-level step in natural numbers with separate slot
bounds (`StepOk3`, the `Mx`, `Mu`, `My` version of `SlotCheck.StepOk`), and `nest_growth_of_checks`,
which turns the step check, a checked table of level counts and a window where every phase has a
layout into `C₀ μ^n` distinct values. (`SlotCheck`'s step check is the case of one bound: in the
README's cleanup list.)
-/
import PtpLean.NestSlots
import PtpLean.SlotCheck

namespace PtpLean
open SlotCert

/-- The right side of the one-level check, times `mn^(3M)`, at `μ = mn / md`. -/
def stepRHS3 (P Mx Mu My : ℕ) (K : SlotCounts) (mn md : ℕ) (vt : List (List ℕ)) (h e : ℕ) : ℕ :=
  ((List.range Mx).map fun i => ((List.range (Mu + 1)).map fun Lu =>
    ((List.range (My + 1)).map fun Ly =>
      K.w h (i + 1) (subMod P e (Lu + Ly)) Lu * K.yc (subMod P e Ly) Ly *
        md ^ (i + 1 + Lu + Ly) * mn ^ ((Mx + Mu + My) - (i + 1 + Lu + Ly)) *
        get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly))).sum).sum).sum

/-- The one-level check: `v ≤ T v` at `1/μ`, multiplied by `mn^(3M)`. -/
def StepOk3 (P Mx Mu My : ℕ) (K : SlotCounts) (mn md : ℕ) (vt : List (List ℕ)) : Prop :=
  ∀ h < P, ∀ e < P, get2 vt h e * mn ^ ((Mx + Mu + My)) ≤ stepRHS3 P Mx Mu My K mn md vt h e

theorem hstep3_of_stepOk3 {P Mx Mu My : ℕ} {K : SlotCounts} {mn md : ℕ} (hmn : 0 < mn) (hmd : 0 < md)
    {vt : List (List ℕ)} (hS : StepOk3 P Mx Mu My K mn md vt) :
    ∀ h < P, ∀ e < P, (get2 vt h e : ℚ) ≤
      ∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1), ∑ Ly ∈ Finset.range (My + 1),
        (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          ((mn : ℚ) / md) ^ (i + 1 + Lu + Ly) *
            (get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℚ) := by
  intro h hh e he
  have hD : (0 : ℚ) < (mn : ℚ) ^ ((Mx + Mu + My)) := by positivity
  have hmnq : (0 : ℚ) < mn := by exact_mod_cast hmn
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  -- each term is the natural-number term divided by mn^(3M)
  have hterm : ∀ i ∈ Finset.range Mx, ∀ Lu ∈ Finset.range (Mu + 1), ∀ Ly ∈ Finset.range (My + 1),
      (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          ((mn : ℚ) / md) ^ (i + 1 + Lu + Ly) *
            (get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℚ) =
      ((K.w h (i + 1) (subMod P e (Lu + Ly)) Lu * K.yc (subMod P e Ly) Ly *
        md ^ (i + 1 + Lu + Ly) * mn ^ ((Mx + Mu + My) - (i + 1 + Lu + Ly)) *
        get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℕ) : ℚ) / (mn : ℚ) ^ ((Mx + Mu + My)) := by
    intro i hi Lu hLu Ly hLy
    simp only [Finset.mem_range] at hi hLu hLy
    have hsplit : (mn : ℚ) ^ ((Mx + Mu + My)) =
        (mn : ℚ) ^ (i + 1 + Lu + Ly) * (mn : ℚ) ^ ((Mx + Mu + My) - (i + 1 + Lu + Ly)) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, div_pow]
    push_cast
    field_simp
  have hsum : (∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1), ∑ Ly ∈ Finset.range (My + 1),
      (K.w h (i + 1) (subMod P e (Lu + Ly)) Lu : ℚ) * (K.yc (subMod P e Ly) Ly : ℚ) /
          ((mn : ℚ) / md) ^ (i + 1 + Lu + Ly) *
            (get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) : ℚ)) =
      (stepRHS3 P Mx Mu My K mn md vt h e : ℚ) / (mn : ℚ) ^ ((Mx + Mu + My)) := by
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun Lu hLu =>
      Finset.sum_congr rfl fun Ly hLy => hterm i hi Lu hLu Ly hLy]
    simp only [← Finset.sum_div]
    congr 1
    have hnat : stepRHS3 P Mx Mu My K mn md vt h e =
        ∑ i ∈ Finset.range Mx, ∑ Lu ∈ Finset.range (Mu + 1), ∑ Ly ∈ Finset.range (My + 1),
          K.w h (i + 1) (subMod P e (Lu + Ly)) Lu * K.yc (subMod P e Ly) Ly *
            md ^ (i + 1 + Lu + Ly) * mn ^ ((Mx + Mu + My) - (i + 1 + Lu + Ly)) *
            get2 vt ((h + (i + 1)) % P) (subMod P e (Lu + Ly)) := by
      unfold stepRHS3
      simp only [sum_range_list]
    rw [hnat]
    push_cast
    rfl
  rw [hsum, le_div_iff₀ hD]
  exact_mod_cast hS h hh e he

/-- **Growth from checked numbers, nested.** With a checked table of level counts (`hloc`), the
step check at `μ = mn / md` (`StepOk3`), a vector bounded by `Vmax`, and a layout of the renewal
family at every length of a window from `n₀`, the `n` digits from phase `h` make at least
`μ^n / (μ^(n₀ + Mx + Mu + My) (Vmax + 1))` distinct nested values, for every `n ≥ n₀`. -/
theorem nest_growth_of_checks {b : ℕ} {p : List ℕ} {C : NestCert b p} (hL : C.LevelsOk)
    (D : NestCert.NestDecoder C.B C.zmin) (K : NestCounts)
    (hbase : ∀ h L1 L, K.base h L1 L ≤ (C.X h L1).card * (C.Z ((h + L1) % p.length) L).card)
    (hw : ∀ h L1 g Lu, K.w h L1 g Lu ≤ (C.W h L1 g Lu).card)
    (hy : ∀ g Ly, K.yc g Ly ≤ (C.Y g Ly).card)
    (Ls Mx Mu My : ℕ) (T : ℕ → ℕ → ℕ → ℕ)
    (hloc : ∀ ℓ h n, T ℓ h n ≤ locB p.length Mx Mu K T ℓ h n)
    (K'' : SlotCounts) (hKb : ∀ h L1 L, K''.base h L1 L ≤ (renewK Ls K T).base h L1 L)
    (hKw : ∀ h L1 g Lu, K''.w h L1 g Lu ≤ (renewK Ls K T).w h L1 g Lu)
    (hKy : ∀ g Ly, K''.yc g Ly ≤ (renewK Ls K T).yc g Ly) (hP : 0 < p.length)
    (mn md : ℕ) (hmd : 0 < md) (hμ : md ≤ mn) (vt : List (List ℕ)) (Vmax : ℕ)
    (hV : ∀ h < p.length, ∀ e < p.length, get2 vt h e ≤ Vmax)
    (hS : StepOk3 p.length Mx Mu My K'' mn md vt)
    (n₀ : ℕ) (hwin : ∀ n < Mx + Mu + My + 1, ∀ h < p.length,
      1 ≤ dpCount3 p.length Mx Mu My K'' h (n₀ + n)) :
    ∀ n, n₀ ≤ n → ∀ h < p.length,
      1 / (((mn : ℚ) / md) ^ (n₀ + (Mx + Mu + My)) * (Vmax + 1)) * ((mn : ℚ) / md) ^ n *
        (get2 vt h ((h + n) % p.length) : ℚ) ≤ (C.highVals Ls (n + 1) h n).card := by
  intro n hn h hh
  set μ : ℚ := (mn : ℚ) / md with hμdef
  have hmn : 0 < mn := by omega
  have hμ1 : 1 ≤ μ := by
    rw [hμdef, le_div_iff₀ (by exact_mod_cast hmd)]; simp; exact_mod_cast hμ
  have hμ0 : 0 < μ := by linarith
  refine NestCert.nest_growth hL D K hbase hw hy Ls Mx Mu T hloc K'' hKb hKw hKy hP μ
    (1 / (μ ^ (n₀ + (Mx + Mu + My)) * (Vmax + 1))) (fun h e => (get2 vt h e : ℚ)) n₀ hμ0
    (by positivity) (hstep3_of_stepOk3 hmn hmd hS) ?_ n hn h hh
  intro m hm1 hm2 h' hh'
  have hd := hwin (m - n₀) (by omega) h' hh'
  rw [show n₀ + (m - n₀) = m by omega] at hd
  have hv := hV h' hh' ((h' + m) % p.length) (Nat.mod_lt _ hP)
  have hpow : μ ^ m ≤ μ ^ (n₀ + (Mx + Mu + My)) := pow_le_pow_right₀ hμ1 hm2
  have hle : 1 / (μ ^ (n₀ + (Mx + Mu + My)) * (Vmax + 1)) * μ ^ m *
      (get2 vt h' ((h' + m) % p.length) : ℚ) ≤ 1 := by
    have hA : (0 : ℚ) < μ ^ (n₀ + (Mx + Mu + My)) * (Vmax + 1) := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hA, one_mul]
    have hv' : (get2 vt h' ((h' + m) % p.length) : ℚ) ≤ Vmax + 1 := by
      have : (get2 vt h' ((h' + m) % p.length) : ℚ) ≤ Vmax := by exact_mod_cast hv
      linarith
    exact mul_le_mul hpow hv' (by positivity) (by positivity)
  exact hle.trans (by exact_mod_cast hd)


/-! ### The window from a checked table -/

/-- One step of the kernel's count, evaluated on a table `Dt` (list sums). -/
def locD (P Mx Mu My : ℕ) (K : SlotCounts) (Dt : ℕ → ℕ → ℕ) (h n : ℕ) : ℕ :=
  ((List.range Mx).map fun i => if i + 1 ≤ n then K.base h (i + 1) (n - (i + 1)) else 0).sum +
  ((List.range Mx).map fun i => ((List.range (Mu + 1)).map fun Lu =>
    ((List.range (My + 1)).map fun Ly =>
      if i + 1 + Lu + Ly < n then
        K.w h (i + 1) ((h + (n - (Lu + Ly))) % P) Lu * K.yc ((h + (n - Ly)) % P) Ly *
          Dt ((h + (i + 1)) % P) (n - (i + 1 + Lu + Ly))
      else 0).sum).sum).sum

/-- **A table checked one entry at a time is a lower bound for the kernel's count**, up to the
length checked; so the window can be checked on the table, without evaluating `dpCount3`. -/
theorem table_le_dpCount3 {P Mx Mu My : ℕ} (K : SlotCounts) (Dt : ℕ → ℕ → ℕ) (N : ℕ)
    (hloc : ∀ n ≤ N, ∀ h < P, Dt h n ≤ locD P Mx Mu My K Dt h n) :
    ∀ n ≤ N, ∀ h < P, Dt h n ≤ dpCount3 P Mx Mu My K h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h hh
  refine le_trans (hloc n hn h hh) ?_
  rcases n with _ | n
  · rw [dpCount3_zero]
    simp [locD]
  · rw [dpCount3_succ Mx Mu My K hh, locD, sum_range_list, sum_range_list]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum; intro i _
    rw [sum_range_list]
    apply Finset.sum_le_sum; intro Lu _
    rw [sum_range_list]
    apply Finset.sum_le_sum; intro Ly _
    split_ifs with hlt
    · exact Nat.mul_le_mul_left _ (ih _ (by omega) (by omega) _ (Nat.mod_lt _ (by omega)))
    · exact le_rfl

/-! ### Level tables with precomputed `y` options -/

/-- `locB` with the `y` options read from a table `Yf k g Ly` (for level `k + 2`) instead of
summing the levels below inside every term: the kernel's work per entry drops by the number of
levels. -/
def locBY (P Mx Mu : ℕ) (K : NestCounts) (T Yf : ℕ → ℕ → ℕ → ℕ) (ℓ h n : ℕ) : ℕ :=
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

/-- With `y` options below the true ones, `locBY` is below `locB`. -/
theorem locBY_le_locB (P Mx Mu : ℕ) (K : NestCounts) (T Yf : ℕ → ℕ → ℕ → ℕ)
    (hY : ∀ k g Ly, Yf k g Ly ≤ K.yc g Ly + 2 * ((List.range (k + 2)).map fun j => T j g Ly).sum)
    (ℓ h n : ℕ) : locBY P Mx Mu K T Yf ℓ h n ≤ locB P Mx Mu K T ℓ h n := by
  rcases ℓ with _ | _ | k
  · exact le_rfl
  · exact le_rfl
  · simp only [locBY, locB]
    apply List.sum_le_sum; intro i _
    apply List.sum_le_sum; intro Lu _
    apply List.sum_le_sum; intro Ly _
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hY _ _ _))
    · exact le_rfl

end PtpLean
