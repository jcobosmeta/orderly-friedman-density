/-
# Matveev's theorem (rational case), as a hypothesis

`MatveevRational` is Matveev's explicit lower bound for linear forms in logarithms, in the case
where every number is a positive rational. It is **stated, not proved**: no one has formalized it
(it rests on Baker's method, about 100 pages across Matveev's two papers). Theorems that use it
take it as a hypothesis, so `#print axioms` never shows it; it shows up as an assumption of the
statement.

Since it becomes part of what a reader must trust, it should be checked against the original:

  E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the
  logarithms of algebraic numbers. II*, Izv. Ross. Akad. Nauk Ser. Mat. 64:6 (2000) 125–180;
  English: Izv. Math. 64:6 (2000) 1217–1269, Corollary 2.3 (full text at
  https://mathnet.ru/eng/im314).

Checked against the English text (pp. 1218–1219): Corollary 2.3 bounds the linear form itself,
`ln |Λ| > -C₁(n) D² Ω ln(eD) ln(eB)` with `Λ = b₁ ln α₁ + … + bₙ ln αₙ` (1.1), `Ω = A₁ ⋯ Aₙ`,
`Aⱼ ≥ max(D h(αⱼ), |ln αⱼ|, 0.16)` (2.4), `B` replaceable by `max |bⱼ|` (1.4), and for a real
field (`κ = 1`) `C₁(n) ≤ (e/2) 30^(n+3) n^4.5 < 1.4 · 30^(n+3) n^4.5` (2.6). The logarithms are
"non-zero values" (Section 2), so every `αⱼ ≠ 1` here. In the rational case `D = 1`, so
`D² ln(eD) = 1`, `ln(eB) = 1 + ln B`, and the height of `r/s` in lowest terms is
`log max(|r|, s)`.

`linFormBound_of_matveev` turns it into the `LinFormBound` that the decoding lemma needs, for the
three-term form `E' log x' - E log x + log (u'/u)`, with every constant explicit.
-/
import PtpLean.Decoding
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PtpLean

/-- The logarithmic height of a rational `r/s` in lowest terms: `log max(|r|, s)`. -/
noncomputable def ratHeight (q : ℚ) : ℝ := Real.log (max q.num.natAbs q.den : ℕ)

/-- **Matveev's theorem, rational case** (Matveev 2000, Corollary 2.3, with `D = 1`, `κ = 1`).

Let `α₁, …, αₙ` be positive rationals, all `≠ 1`, and `b₁, …, bₙ` integers with
`Λ = b₁ log α₁ + … + bₙ log αₙ ≠ 0`. Let `B ≥ max |bⱼ|` (and `B ≥ 1`), and
`Aⱼ ≥ max(h(αⱼ), |log αⱼ|, 0.16)`. Then
`log |Λ| > -1.4 · 30^(n+3) · n^4.5 · (1 + log B) · A₁ ⋯ Aₙ`.

A statement only: it is used as a hypothesis, never proved here. -/
def MatveevRational : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℚ) (b : Fin n → ℤ) (B : ℝ) (A : Fin n → ℝ),
    (∀ j, 0 < α j) → (∀ j, α j ≠ 1) → 1 ≤ B → (∀ j, |(b j : ℝ)| ≤ B) →
    (∀ j, ratHeight (α j) ≤ A j) → (∀ j, |Real.log (α j)| ≤ A j) → (∀ j, 0.16 ≤ A j) →
    (∑ j, (b j : ℝ) * Real.log (α j)) ≠ 0 →
    -(1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * ∏ j, A j) <
      Real.log |∑ j, (b j : ℝ) * Real.log (α j)|

/-! ### Heights of the numbers in our form -/

theorem ratHeight_natCast (n : ℕ) (hn : 1 ≤ n) : ratHeight (n : ℚ) = Real.log n := by
  simp [ratHeight, Rat.num_natCast, Rat.den_natCast, max_eq_left hn]

/-- The height of `a / b` is at most `log max(a, b)`. -/
theorem ratHeight_div_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ratHeight ((a : ℚ) / b) ≤ Real.log (max a b : ℕ) := by
  have hq : ((a : ℚ) / b) = Rat.divInt a b := by rw [Rat.divInt_eq_div]; push_cast; rfl
  have hnum : ((a : ℚ) / b).num.natAbs ≤ a := by
    rw [hq]
    have := Rat.num_dvd (a : ℤ) (b := (b : ℤ)) (by exact_mod_cast (show b ≠ 0 by omega))
    have h2 := Int.natAbs_le_of_dvd_ne_zero this (by exact_mod_cast (show a ≠ 0 by omega))
    simpa using h2
  have hden : ((a : ℚ) / b).den ≤ b := by
    rw [hq]
    have := Rat.den_dvd (a : ℤ) (b : ℤ)
    have h2 := Int.le_of_dvd (by exact_mod_cast (show 0 < b by omega)) this
    exact_mod_cast h2
  unfold ratHeight
  apply Real.log_le_log
  · have : 0 < ((a : ℚ) / b).den := Rat.den_pos _
    have : 0 < max ((a : ℚ) / b).num.natAbs ((a : ℚ) / b).den := lt_max_of_lt_right this
    exact_mod_cast this
  · exact_mod_cast max_le_max hnum hden

/-- `log n ≤ B log 2` below `2^B`. -/
theorem log_le_of_lt_two_pow {n B : ℕ} (hn : 1 ≤ n) (hB : n < 2 ^ B) :
    Real.log n ≤ B * Real.log 2 := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hn)
  exact_mod_cast hB.le

/-! ### From Matveev to `LinFormBound` -/

/-- The exponent in Matveev's bound for our three-term form with values below `2^B`:
`1.4 · 30^6 · 3^4.5 · (B log 2)^3`. -/
noncomputable def matveevK (B : ℕ) : ℝ :=
  1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * (B * Real.log 2) ^ 3

/-- The lower bound Matveev gives: `exp(-K) (M + 2)^(-K)`, with `K = matveevK B`. -/
noncomputable def matveevF (B : ℕ) (M : ℕ) : ℝ :=
  Real.exp (-matveevK B) * ((M : ℝ) + 2) ^ (-matveevK B)

theorem matveevK_pos {B : ℕ} (hB : 1 ≤ B) : 0 < matveevK B := by
  unfold matveevK
  have : (0 : ℝ) < B * Real.log 2 :=
    mul_pos (by exact_mod_cast hB) (Real.log_pos (by norm_num))
  positivity

theorem matveevF_antitone {B : ℕ} (hB : 1 ≤ B) : Antitone (matveevF B) := by
  intro M N hMN
  unfold matveevF
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : M + 2 ≤ N + 2))
  linarith [matveevK_pos hB]

/-- **Matveev gives the bound the decoding lemma needs**: for values below `2^B`, a nonzero form
`E' log x' - E log x + log (u'/u)` is at least `exp(-K) (max(E, E') + 2)^(-K)`. Three terms, or
two when `u = u'` (Matveev's logarithms are non-zero). -/
theorem linFormBound_of_matveev (hM : MatveevRational) {B : ℕ} (hB : 1 ≤ B) :
    LinFormBound B (matveevF B) := by
  intro x x' u u' E E' hx hxB hx' hx'B hu huB hu' hu'B hne
  set Bnd : ℝ := max (max (E : ℝ) E') 1 with hBnd
  set A : ℝ := B * Real.log 2 with hA
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hA16 : (0.16 : ℝ) ≤ A := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    rw [hA]; nlinarith
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx'R : (1 : ℝ) ≤ x' := by exact_mod_cast (show 1 ≤ x' by omega)
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hu'R : (1 : ℝ) ≤ u' := by exact_mod_cast hu'
  have hBnd1 : (1 : ℝ) ≤ Bnd := le_max_right _ _
  have hBndpos : 0 < Bnd := by linarith
  have hL1 : (1 : ℝ) ≤ 1 + Real.log Bnd := by linarith [Real.log_nonneg hBnd1]
  have hEB : |((-(E : ℤ) : ℤ) : ℝ)| ≤ Bnd := by
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    exact le_max_of_le_left (le_max_left _ _)
  have hE'B : |(((E' : ℤ)) : ℝ)| ≤ Bnd := by
    push_cast; rw [abs_of_nonneg (by positivity)]; exact le_max_of_le_left (le_max_right _ _)
  have hxA : ratHeight (x : ℚ) ≤ A := by
    rw [ratHeight_natCast x (by omega)]; exact log_le_of_lt_two_pow (by omega) hxB
  have hx'A : ratHeight (x' : ℚ) ≤ A := by
    rw [ratHeight_natCast x' (by omega)]; exact log_le_of_lt_two_pow (by omega) hx'B
  have hlxA : |Real.log (((x : ℚ)) : ℝ)| ≤ A := by
    push_cast
    rw [abs_of_nonneg (Real.log_nonneg hxR)]; exact log_le_of_lt_two_pow (by omega) hxB
  have hlx'A : |Real.log (((x' : ℚ)) : ℝ)| ≤ A := by
    push_cast
    rw [abs_of_nonneg (Real.log_nonneg hx'R)]; exact log_le_of_lt_two_pow (by omega) hx'B
  have hx1 : (x : ℚ) ≠ 1 := by exact_mod_cast (show x ≠ 1 by omega)
  have hx'1 : (x' : ℚ) ≠ 1 := by exact_mod_cast (show x' ≠ 1 by omega)
  -- any Matveev constant c ≤ K (1 + log Bnd) gives the bound
  have hfinish : ∀ c : ℝ, c ≤ matveevK B * (1 + Real.log Bnd) →
      -c < Real.log |linForm x x' u u' E E'| →
        matveevF B (max E E') ≤ |linForm x x' u u' E E'| := by
    intro c hc hlog
    have hΛpos : 0 < |linForm x x' u u' E E'| := abs_pos.mpr hne
    have hlt : Real.exp (-matveevK B) * Bnd ^ (-matveevK B) < |linForm x x' u u' E E'| := by
      rw [← Real.exp_log hΛpos, Real.rpow_def_of_pos hBndpos, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      nlinarith
    have hBndM : Bnd ≤ ((max E E' : ℕ) : ℝ) + 2 := by
      rw [hBnd]
      push_cast
      apply max_le
      · apply max_le <;> [linarith [le_max_left (E : ℝ) E']; linarith [le_max_right (E : ℝ) E']]
      · have : (0 : ℝ) ≤ max (E : ℝ) E' := le_max_of_le_left (by positivity)
        linarith
    have hmono : (((max E E' : ℕ) : ℝ) + 2) ^ (-matveevK B) ≤ Bnd ^ (-matveevK B) :=
      Real.rpow_le_rpow_of_nonpos hBndpos hBndM (by linarith [matveevK_pos hB])
    unfold matveevF
    calc Real.exp (-matveevK B) * (((max E E' : ℕ) : ℝ) + 2) ^ (-matveevK B)
        ≤ Real.exp (-matveevK B) * Bnd ^ (-matveevK B) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ ≤ |linForm x x' u u' E E'| := hlt.le
  by_cases huu : u = u'
  · -- two terms: E' log x' - E log x
    subst huu
    have hsum : (∑ j : Fin 2, ((![(E' : ℤ), -(E : ℤ)] j : ℤ) : ℝ) *
        Real.log ((![(x' : ℚ), (x : ℚ)] j : ℚ) : ℝ)) = linForm x x' u u E E' := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      rw [linForm]
      ring
    have hmat := hM 2 ![(x' : ℚ), (x : ℚ)] ![(E' : ℤ), -(E : ℤ)] Bnd (fun _ => A)
      (by intro j; fin_cases j <;> simp <;> positivity)
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        · exact hx'1
        · exact hx1)
      hBnd1
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        · exact hE'B
        · exact hEB)
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        · exact hx'A
        · exact hxA)
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        · exact hlx'A
        · exact hlxA)
      (fun _ => hA16)
      (by rw [hsum]; exact hne)
    rw [hsum] at hmat
    have hprod : (∏ _j : Fin 2, A) = A ^ 2 := by simp
    rw [hprod] at hmat
    refine hfinish _ ?_ hmat
    -- 30^5 2^4.5 A^2 ≤ 30^6 3^4.5 A^3, as 2^4.5 ≤ 3^4.5 and 1 ≤ 30 A
    have h23 : (2 : ℝ) ^ (4.5 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hA2 : A ^ 2 ≤ 30 * A ^ 3 := by nlinarith [sq_nonneg A]
    have hkey : (2 : ℝ) ^ (4.5 : ℝ) * A ^ 2 ≤ (3 : ℝ) ^ (4.5 : ℝ) * (30 * A ^ 3) :=
      mul_le_mul h23 hA2 (by positivity) (by positivity)
    have hkey' := mul_le_mul_of_nonneg_left hkey
      (show (0 : ℝ) ≤ 1.4 * 30 ^ 5 * (1 + Real.log Bnd) by positivity)
    calc 1.4 * 30 ^ (2 + 3) * ((2 : ℕ) : ℝ) ^ (4.5 : ℝ) * (1 + Real.log Bnd) * A ^ 2
        = 1.4 * 30 ^ 5 * (1 + Real.log Bnd) * ((2 : ℝ) ^ (4.5 : ℝ) * A ^ 2) := by
          push_cast; ring
      _ ≤ 1.4 * 30 ^ 5 * (1 + Real.log Bnd) * ((3 : ℝ) ^ (4.5 : ℝ) * (30 * A ^ 3)) := hkey'
      _ = matveevK B * (1 + Real.log Bnd) := by rw [matveevK, ← hA]; ring
  · -- three terms: E' log x' - E log x + log (u'/u)
    have hu1 : (u' : ℚ) / u ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (by exact_mod_cast (show u ≠ 0 by omega))] at h
      exact huu (by exact_mod_cast h.symm)
    have hsum : (∑ j : Fin 3, ((![(E' : ℤ), -(E : ℤ), 1] j : ℤ) : ℝ) *
        Real.log ((![(x' : ℚ), (x : ℚ), (u' : ℚ) / u] j : ℚ) : ℝ)) = linForm x x' u u' E E' := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      push_cast
      rw [Real.log_div (by linarith) (by linarith), linForm]
      ring
    have hmat := hM 3 ![(x' : ℚ), (x : ℚ), (u' : ℚ) / u] ![(E' : ℤ), -(E : ℤ), 1] Bnd
      (fun _ => A)
      (by intro j; fin_cases j <;> simp <;> positivity)
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        · exact hx'1
        · exact hx1
        · exact hu1)
      hBnd1
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        · exact hE'B
        · exact hEB
        · rw [Int.cast_one, abs_one]; exact hBnd1)
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        · exact hx'A
        · exact hxA
        · calc ratHeight ((u' : ℚ) / u) ≤ Real.log (max u' u : ℕ) := ratHeight_div_le hu' hu
            _ ≤ A := log_le_of_lt_two_pow (by omega) (max_lt hu'B huB))
      (by
        intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        · exact hlx'A
        · exact hlxA
        · push_cast
          rw [Real.log_div (by linarith) (by linarith)]
          have h1 := log_le_of_lt_two_pow (by omega) hu'B
          have h2 := log_le_of_lt_two_pow (by omega) huB
          have h3 := Real.log_nonneg hu'R
          have h4 := Real.log_nonneg huR
          rw [abs_le]; constructor <;> linarith)
      (fun _ => hA16)
      (by rw [hsum]; exact hne)
    rw [hsum] at hmat
    have hprod : (∏ _j : Fin 3, A) = A ^ 3 := by simp
    rw [hprod] at hmat
    refine hfinish _ (le_of_eq ?_) hmat
    rw [matveevK, ← hA]; push_cast; ring

/-- With Matveev's theorem, the decoding lemma's threshold exists for every `B ≥ 1`. -/
theorem exists_threshold_of_matveev (B : ℕ) :
    ∃ E₀, B + 1 ≤ E₀ ∧
      ∀ E, E₀ ≤ E → (2 : ℝ) ^ (B + 2) / 2 ^ E < matveevF B (B * (E + 1) + 1) :=
  exists_threshold (c := Real.exp (-matveevK B)) (κ := matveevK B) (Real.exp_pos _)
    (fun _ => le_rfl)

end PtpLean
