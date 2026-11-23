/-
# The decoding lemma

The slot encoding of bases 6 to 10 stacks values `x^E · u + y`. To count values by counting
layouts, two layouts with the same value must be the same layout. This file proves the step
that makes it work (paper, Theorem 5.3 and Appendix A):

  if `x^E u + y = x'^E' u' + y'`, with `x, x'` not perfect powers, `x ∤ u`, `x' ∤ u'`,
  everything below `2^B`, and `E, E'` large, then `x = x'`, `E = E'`, `u = u'` and `y = y'`.

It comes in two steps.

* **Products** (`decode_products`): if `x^E u = x'^E' u'` with `E, E' ≥ B²`, then `x = x'`,
  `E = E'` and `u = u'`. Prime factorizations only: no transcendence.
* **Sums** (`decode_sums`): if `x^E u ≠ x'^E' u'` the two products differ by less than
  `2^(B+1)`, so the linear form `E' log x' - E log x + log u' - log u` is nonzero and smaller than
  about `2^(B+2-E)`. A lower bound for such forms rules this out once `E` is large.

The lower bound is a hypothesis, `LinFormBound B f`: "whenever the form is nonzero, it is at
least `f` of the larger exponent". Matveev's theorem gives such an `f` (explicit), and so does
any bound that is polynomial in the exponents (for example an ineffective one). Which one is
used is decided later, when a base's theorem is stated.
-/
import PtpLean.Towers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PtpLean

/-! ### Products -/

/-- `2^(v_p n) ≤ n`. -/
theorem two_pow_factorization_le {n : ℕ} (hn : n ≠ 0) (p : ℕ) : 2 ^ n.factorization p ≤ n := by
  by_cases hp : p.Prime
  · calc 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
  · rw [Nat.factorization_eq_zero_of_not_prime n hp, pow_zero]
    omega

theorem lt_of_two_pow_le {a n B : ℕ} (h : 2 ^ a ≤ n) (hB : n < 2 ^ B) : a < B := by
  by_contra hge
  have : 2 ^ B ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Below `2^B`, every prime exponent is below `B`. -/
theorem factorization_lt {n B : ℕ} (hn : n ≠ 0) (hB : n < 2 ^ B) (p : ℕ) :
    n.factorization p < B :=
  lt_of_two_pow_le (two_pow_factorization_le hn p) hB

/-- Below `2^B`, two different prime exponents add up to less than `B`. -/
theorem factorization_add_lt {n B : ℕ} (hn : n ≠ 0) (hB : n < 2 ^ B) {p q : ℕ} (hpq : p ≠ q) :
    n.factorization p + n.factorization q < B := by
  by_cases hp : p.Prime
  · by_cases hq : q.Prime
    · have hcop : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)
      have hdvd : p ^ n.factorization p * q ^ n.factorization q ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p) (Nat.ordProj_dvd n q)
      apply lt_of_two_pow_le _ hB
      rw [pow_add]
      calc 2 ^ n.factorization p * 2 ^ n.factorization q
          ≤ p ^ n.factorization p * q ^ n.factorization q :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le _) (Nat.pow_le_pow_left hq.two_le _)
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    · rw [Nat.factorization_eq_zero_of_not_prime n hq, add_zero]
      exact factorization_lt hn hB p
  · rw [Nat.factorization_eq_zero_of_not_prime n hp, zero_add]
    exact factorization_lt hn hB q

/-- The arithmetic heart of `decode_products`: two prime equations
`E a_p + s_p = E' b_p + t_p` and `E a_q + s_q = E' b_q + t_q`, with `0 ≤ s, t < B`,
`b_p + b_q < B` and a nonzero determinant `a_p b_q - a_q b_p`, force `E < B²`. -/
theorem det_core {B E E' ap aq bp bq sp sq tp tq : ℤ} (hE : B ^ 2 ≤ E) (hB : 1 ≤ B)
    (h1 : E * ap + sp = E' * bp + tp) (h2 : E * aq + sq = E' * bq + tq)
    (hbp : 0 ≤ bp) (hbq : 0 ≤ bq) (hb : bp + bq < B)
    (hsp : 0 ≤ sp) (hsp' : sp < B) (hsq : 0 ≤ sq) (hsq' : sq < B)
    (htp : 0 ≤ tp) (htp' : tp < B) (htq : 0 ≤ tq) (htq' : tq < B)
    (hD : ap * bq - aq * bp ≠ 0) : False := by
  have key : E * (ap * bq - aq * bp) = bq * (tp - sp) - bp * (tq - sq) := by
    linear_combination bq * h1 - bp * h2
  have hE0 : 0 ≤ E := le_trans (sq_nonneg B) hE
  have hl : E ≤ |E * (ap * bq - aq * bp)| := by
    rw [abs_mul, abs_of_nonneg hE0]
    exact le_mul_of_one_le_right hE0 (Int.one_le_abs hD)
  have d1 : |tp - sp| ≤ B - 1 := by rw [abs_le]; constructor <;> linarith
  have d2 : |tq - sq| ≤ B - 1 := by rw [abs_le]; constructor <;> linarith
  have hr : |bq * (tp - sp) - bp * (tq - sq)| ≤ (bp + bq) * (B - 1) := by
    calc |bq * (tp - sp) - bp * (tq - sq)| ≤ |bq * (tp - sp)| + |bp * (tq - sq)| := abs_sub _ _
      _ = bq * |tp - sp| + bp * |tq - sq| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hbq, abs_of_nonneg hbp]
      _ ≤ bq * (B - 1) + bp * (B - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left d1 hbq) (mul_le_mul_of_nonneg_left d2 hbp)
      _ = (bp + bq) * (B - 1) := by ring
  have hbb : (bp + bq) * (B - 1) ≤ (B - 1) * (B - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsq : (B - 1) * (B - 1) < B ^ 2 := by nlinarith
  rw [key] at hl
  linarith

/-- **Decoding, products.** If `x^E u = x'^E' u'`, with `x, x'` not perfect powers, `x ∤ u`,
`x' ∤ u'`, all four below `2^B` and `E, E' ≥ B²`, then `x = x'`, `E = E'` and `u = u'`.

Prime by prime, `E a_p + v_p(u) = E' a'_p + v_p(u')` (`a`, `a'` the exponents of `x`, `x'`). If
the exponent vectors `a`, `a'` were not proportional, two primes would give
`E (a_p a'_q - a_q a'_p) = a'_q (v_p u' - v_p u) - a'_p (v_q u' - v_q u)`, so `E < B²`. So they
are proportional, `x^(a'_p) = x'^(a_p)`, and `x = x'` (neither is a perfect power); then
`x ∤ u` forces `E = E'`. -/
theorem decode_products {B x x' u u' E E' : ℕ}
    (hx : 2 ≤ x) (hx' : 2 ≤ x') (hxB : x < 2 ^ B) (hx'B : x' < 2 ^ B)
    (hxp : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x) (hxp' : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x')
    (hu : 1 ≤ u) (hu' : 1 ≤ u') (huB : u < 2 ^ B) (hu'B : u' < 2 ^ B)
    (hxu : ¬ x ∣ u) (hxu' : ¬ x' ∣ u')
    (hE : B ^ 2 ≤ E) (hE' : B ^ 2 ≤ E')
    (h : x ^ E * u = x' ^ E' * u') : x = x' ∧ E = E' ∧ u = u' := by
  have hx0 : x ≠ 0 := by omega
  have hx'0 : x' ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hu'0 : u' ≠ 0 := by omega
  have hB1 : 1 ≤ B := by
    by_contra h0
    have : B = 0 := by omega
    rw [this] at hxB
    simp at hxB
    omega
  -- prime by prime
  have hfac : ∀ p, E * x.factorization p + u.factorization p =
      E' * x'.factorization p + u'.factorization p := by
    intro p
    have := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero E hx0) hu0,
      Nat.factorization_mul (pow_ne_zero E' hx'0) hu'0, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  -- the exponent vectors are proportional
  have hprop : ∀ p q, x.factorization p * x'.factorization q =
      x.factorization q * x'.factorization p := by
    intro p q
    by_contra hD
    have hpq : p ≠ q := by
      rintro rfl
      exact hD rfl
    have h1 := hfac p
    have h2 := hfac q
    have hsp := factorization_lt hu0 huB p
    have hsq := factorization_lt hu0 huB q
    have hsp' := factorization_lt hu'0 hu'B p
    have hsq' := factorization_lt hu'0 hu'B q
    have ha' := factorization_add_lt hx'0 hx'B hpq
    -- in ℤ: two prime equations with a nonzero determinant force E < B²
    have hD' : ((x.factorization p : ℕ) : ℤ) * (x'.factorization q : ℕ) -
        ((x.factorization q : ℕ) : ℤ) * (x'.factorization p : ℕ) ≠ 0 := by
      intro h0
      apply hD
      have : (((x.factorization p * x'.factorization q : ℕ) : ℤ)) =
          ((x.factorization q * x'.factorization p : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    exact det_core (B := B) (E := E) (E' := E')
      (ap := x.factorization p) (aq := x.factorization q)
      (bp := x'.factorization p) (bq := x'.factorization q)
      (sp := u.factorization p) (sq := u.factorization q)
      (tp := u'.factorization p) (tq := u'.factorization q)
      (by exact_mod_cast hE) (by exact_mod_cast hB1) (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by positivity) (by positivity) (by exact_mod_cast ha')
      (by positivity) (by exact_mod_cast hsp) (by positivity) (by exact_mod_cast hsq)
      (by positivity) (by exact_mod_cast hsp') (by positivity) (by exact_mod_cast hsq') hD'
  -- x = x'
  set p₀ := x.minFac with hp₀
  have hp₀prime : p₀.Prime := Nat.minFac_prime (by omega)
  have ha₀ : 1 ≤ x.factorization p₀ :=
    (hp₀prime.factorization_pos_of_dvd hx0 (Nat.minFac_dvd x))
  have hb₀ : 1 ≤ x'.factorization p₀ := by
    by_contra h0
    have hz : x'.factorization p₀ = 0 := by omega
    have hall : ∀ q, x'.factorization q = 0 := by
      intro q
      have := hprop p₀ q
      rw [hz, mul_zero] at this
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    have : x' = 1 := Nat.eq_of_factorization_eq hx'0 one_ne_zero (fun q => by simp [hall q])
    omega
  have hpow : x ^ x'.factorization p₀ = x' ^ x.factorization p₀ := by
    apply Nat.eq_of_factorization_eq (pow_ne_zero _ hx0) (pow_ne_zero _ hx'0)
    intro q
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [mul_comm, hprop q p₀, mul_comm]
  obtain ⟨rfl, -⟩ := pow_inj_of_not_pow hxp hxp' hb₀ ha₀ hpow
  -- then E = E' and u = u'
  have hxpos : 0 < x := by omega
  rcases lt_trichotomy E E' with hlt | heq | hgt
  · exfalso
    apply hxu
    have : x ^ E' = x ^ E * x ^ (E' - E) := by rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc] at h
    have hu_eq := Nat.eq_of_mul_eq_mul_left (pow_pos hxpos E) h
    rw [hu_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self x (by omega)) _
  · subst heq
    exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hxpos E) h⟩
  · exfalso
    apply hxu'
    have : x ^ E = x ^ E' * x ^ (E - E') := by rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc] at h
    have hu_eq := Nat.eq_of_mul_eq_mul_left (pow_pos hxpos E') h
    rw [← hu_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self x (by omega)) _

/-! ### Sums, from an abstract lower bound -/

/-- The linear form in logarithms behind `x^E u` and `x'^E' u'`: the logarithm of their ratio. -/
noncomputable def linForm (x x' u u' E E' : ℕ) : ℝ :=
  E' * Real.log x' - E * Real.log x + (Real.log u' - Real.log u)

/-- A lower bound for these forms, for values below `2^B`: whenever the form is nonzero, it is at
least `f` of the larger exponent. Matveev's theorem gives one, and so does any bound polynomial
in the exponents. -/
def LinFormBound (B : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x x' u u' E E' : ℕ, 2 ≤ x → x < 2 ^ B → 2 ≤ x' → x' < 2 ^ B → 1 ≤ u → u < 2 ^ B →
    1 ≤ u' → u' < 2 ^ B → linForm x x' u u' E E' ≠ 0 →
      f (max E E') ≤ |linForm x x' u u' E E'|

theorem linForm_eq {x x' u u' E E' : ℕ} (hx : 1 ≤ x) (hx' : 1 ≤ x') (hu : 1 ≤ u)
    (hu' : 1 ≤ u') :
    linForm x x' u u' E E' =
      Real.log ((x' ^ E' * u' : ℕ) : ℝ) - Real.log ((x ^ E * u : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < x := by exact_mod_cast hx
  have h2 : (0 : ℝ) < x' := by exact_mod_cast hx'
  have h3 : (0 : ℝ) < u := by exact_mod_cast hu
  have h4 : (0 : ℝ) < u' := by exact_mod_cast hu'
  push_cast
  rw [Real.log_mul (pow_pos h2 _).ne' h4.ne', Real.log_mul (pow_pos h1 _).ne' h3.ne',
    Real.log_pow, Real.log_pow, linForm]
  ring

/-- `|log a - log b| ≤ |a - b| / min a b`. -/
theorem abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)),
      abs_of_nonneg (by linarith : 0 ≤ b - a), ← Real.log_div hb.ne' ha.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      _ = (b - a) / a := by field_simp
  · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hab)),
      abs_of_nonneg (by linarith : 0 ≤ a - b), ← Real.log_div ha.ne' hb.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      _ = (a - b) / b := by field_simp

/-- The larger exponent is at most `B (E + 1) + 1` when `x^E u` and `x'^E' u'` are close. -/
theorem exp_le_of_close {B x x' u u' E E' : ℕ} (hx : 1 ≤ x) (hxB : x < 2 ^ B) (huB : u < 2 ^ B)
    (hx' : 2 ≤ x') (hu' : 1 ≤ u') (hP : 2 ^ (B + 1) ≤ x ^ E * u)
    (hclose : x' ^ E' * u' ≤ x ^ E * u + 2 ^ (B + 1)) : E' ≤ B * (E + 1) + 1 := by
  have h1 : 2 ^ E' ≤ x' ^ E' * u' :=
    le_trans (Nat.pow_le_pow_left hx' E') (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : x ^ E * u < 2 ^ (B * (E + 1)) := by
    have hxE : 0 < x ^ E := pow_pos (by omega) E
    calc x ^ E * u < x ^ E * 2 ^ B := by nlinarith
      _ ≤ (2 ^ B) ^ E * 2 ^ B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxB.le E)
      _ = 2 ^ (B * (E + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ]
  have h3 : 2 ^ E' < 2 ^ (B * (E + 1) + 1) := by rw [pow_succ]; omega
  by_contra hgt
  have : 2 ^ (B * (E + 1) + 1) ≤ 2 ^ E' := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Decoding, sums.** With a lower bound `f` (decreasing) that beats `2^(B+2) / 2^E` from
`E₀` on, `x^E u + y = x'^E' u' + y'` with `|y|, |y'| < 2^B` and `E, E' ≥ E₀` forces
`x^E u = x'^E' u'`. -/
theorem decode_sums {B : ℕ} {f : ℕ → ℝ} (hf : LinFormBound B f) (hfa : Antitone f) {E₀ : ℕ}
    (hE₀B : B + 1 ≤ E₀)
    (hE₀ : ∀ E, E₀ ≤ E → (2 : ℝ) ^ (B + 2) / 2 ^ E < f (B * (E + 1) + 1))
    {x x' u u' E E' : ℕ} {y y' : ℤ}
    (hx : 2 ≤ x) (hx' : 2 ≤ x') (hxB : x < 2 ^ B) (hx'B : x' < 2 ^ B)
    (hu : 1 ≤ u) (hu' : 1 ≤ u') (huB : u < 2 ^ B) (hu'B : u' < 2 ^ B)
    (hy : |y| < 2 ^ B) (hy' : |y'| < 2 ^ B) (hE : E₀ ≤ E) (hE' : E₀ ≤ E')
    (h : ((x ^ E * u : ℕ) : ℤ) + y = ((x' ^ E' * u' : ℕ) : ℤ) + y') :
    x ^ E * u = x' ^ E' * u' := by
  by_contra hne
  set P := x ^ E * u with hPdef
  set P' := x' ^ E' * u' with hP'def
  -- the products are close: |P - P'| = |y' - y| < 2^(B+1)
  have hdiff : |(P : ℤ) - P'| < 2 ^ (B + 1) := by
    have : (P : ℤ) - P' = y' - y := by linarith
    rw [this, pow_succ]
    calc |y' - y| ≤ |y'| + |y| := abs_sub _ _
      _ < 2 ^ B * 2 := by linarith
  -- and large: both at least 2^E₀ ≥ 2^(B+1)
  have hP2 : 2 ^ E ≤ P := le_trans (Nat.pow_le_pow_left hx E) (Nat.le_mul_of_pos_right _ hu)
  have hP'2 : 2 ^ E' ≤ P' :=
    le_trans (Nat.pow_le_pow_left hx' E') (Nat.le_mul_of_pos_right _ hu')
  have hPB : 2 ^ (B + 1) ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hP2
  have hP'B : 2 ^ (B + 1) ≤ P' := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hP'2
  have hclose1 : P' ≤ P + 2 ^ (B + 1) := by
    have := (abs_lt.mp hdiff).1
    have : (P' : ℤ) ≤ P + 2 ^ (B + 1) := by linarith
    exact_mod_cast this
  have hclose2 : P ≤ P' + 2 ^ (B + 1) := by
    have := (abs_lt.mp hdiff).2
    have : (P : ℤ) ≤ P' + 2 ^ (B + 1) := by linarith
    exact_mod_cast this
  -- the smaller exponent m, and the larger one is at most B (m + 1) + 1
  set m := min E E' with hm
  have hmE₀ : E₀ ≤ m := le_min hE hE'
  have hmax : max E E' ≤ B * (m + 1) + 1 := by
    rcases le_total E E' with hEE | hEE
    · rw [max_eq_right hEE, hm, min_eq_left hEE]
      exact exp_le_of_close (by omega) hxB huB hx' hu' hPB hclose1
    · rw [max_eq_left hEE, hm, min_eq_right hEE]
      exact exp_le_of_close (by omega) hx'B hu'B hx hu hP'B hclose2
  -- the form is nonzero and at most 2^(B+1) / 2^m
  have hPR : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP'R : (0 : ℝ) < P' := by exact_mod_cast (show 0 < P' by omega)
  have hform := linForm_eq (x := x) (x' := x') (u := u) (u' := u') (E := E) (E' := E')
    (by omega) (by omega) hu hu'
  have hne0 : linForm x x' u u' E E' ≠ 0 := by
    rw [hform]
    intro h0
    have : (P' : ℝ) = P := Real.log_injOn_pos (Set.mem_Ioi.mpr hP'R) (Set.mem_Ioi.mpr hPR)
      (by linarith)
    exact hne (by exact_mod_cast this.symm)
  have hmin : (2 : ℝ) ^ m ≤ min (P : ℝ) P' := by
    apply le_min
    · have : 2 ^ m ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)) hP2
      exact_mod_cast this
    · have : 2 ^ m ≤ P' := le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) hP'2
      exact_mod_cast this
  have hupper : |linForm x x' u u' E E'| < (2 : ℝ) ^ (B + 2) / 2 ^ m := by
    rw [hform]
    have hd : |(P' : ℝ) - P| < 2 ^ (B + 1) := by
      have : |((P : ℤ) - P' : ℤ)| < 2 ^ (B + 1) := hdiff
      rw [abs_sub_comm] at this
      exact_mod_cast this
    calc |Real.log (P' : ℝ) - Real.log P| ≤ |(P' : ℝ) - P| / min (P' : ℝ) P :=
          abs_log_sub_log_le hP'R hPR
      _ ≤ |(P' : ℝ) - P| / 2 ^ m := by
          rw [min_comm]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin
      _ < 2 ^ (B + 2) / 2 ^ m := by
          apply div_lt_div_of_pos_right _ (by positivity)
          calc |(P' : ℝ) - P| < 2 ^ (B + 1) := hd
            _ < 2 ^ (B + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
  -- but the lower bound says it is at least f(max E E') ≥ f(B (m+1) + 1) > 2^(B+2) / 2^m
  have hlow := hf x x' u u' E E' hx hxB hx' hx'B hu huB hu' hu'B hne0
  have := hfa hmax
  have := hE₀ m hmE₀
  linarith

/-- **The decoding lemma.** Both steps together: equal values `x^E u + y = x'^E' u' + y'` with
`E, E' ≥ max(B², E₀)` come from the same `x`, `E`, `u` and `y`. -/
theorem decode {B : ℕ} {f : ℕ → ℝ} (hf : LinFormBound B f) (hfa : Antitone f) {E₀ : ℕ}
    (hE₀B : B + 1 ≤ E₀)
    (hE₀ : ∀ E, E₀ ≤ E → (2 : ℝ) ^ (B + 2) / 2 ^ E < f (B * (E + 1) + 1))
    {x x' u u' E E' : ℕ} {y y' : ℤ}
    (hx : 2 ≤ x) (hx' : 2 ≤ x') (hxB : x < 2 ^ B) (hx'B : x' < 2 ^ B)
    (hxp : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x) (hxp' : ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x')
    (hu : 1 ≤ u) (hu' : 1 ≤ u') (huB : u < 2 ^ B) (hu'B : u' < 2 ^ B)
    (hxu : ¬ x ∣ u) (hxu' : ¬ x' ∣ u')
    (hy : |y| < 2 ^ B) (hy' : |y'| < 2 ^ B)
    (hE : E₀ ≤ E) (hE' : E₀ ≤ E') (hEB : B ^ 2 ≤ E) (hE'B : B ^ 2 ≤ E')
    (h : ((x ^ E * u : ℕ) : ℤ) + y = ((x' ^ E' * u' : ℕ) : ℤ) + y') :
    x = x' ∧ E = E' ∧ u = u' ∧ y = y' := by
  have hprod := decode_sums hf hfa hE₀B hE₀ hx hx' hxB hx'B hu hu' huB hu'B hy hy' hE hE' h
  obtain ⟨rfl, rfl, rfl⟩ :=
    decode_products hx hx' hxB hx'B hxp hxp' hu hu' huB hu'B hxu hxu' hEB hE'B hprod
  exact ⟨rfl, rfl, rfl, by linarith⟩

/-! ### From a polynomial bound to a threshold -/

/-- **A threshold exists.** If the lower bound is at least polynomial in the exponent,
`f M ≥ c · (M + 2)^(-κ)` with `c > 0`, then from some `E₀ ≥ B + 1` on, `f` at `B (E + 1) + 1`
beats `2^(B+2) / 2^E`: the exponential wins. Matveev's theorem gives such a bound with `c` and
`κ` explicit; an ineffective bound gives one with `c` and `κ` that merely exist. -/
theorem exists_threshold {B : ℕ} {f : ℕ → ℝ} {c κ : ℝ} (hc : 0 < c)
    (hf : ∀ M : ℕ, c * ((M : ℝ) + 2) ^ (-κ) ≤ f M) :
    ∃ E₀, B + 1 ≤ E₀ ∧ ∀ E, E₀ ≤ E → (2 : ℝ) ^ (B + 2) / 2 ^ E < f (B * (E + 1) + 1) := by
  set k := ⌈κ⌉₊ with hk
  have hκk : κ ≤ k := Nat.le_ceil κ
  -- (n^k / 2^n → 0): from some N on it is below δ
  have hδ : 0 < c / (((B : ℝ) + 3) ^ k * 2 ^ (B + 3)) := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max (B + 1) N, le_max_left _ _, fun E hE => ?_⟩
  have hEN : N ≤ E + 1 := by have := le_max_right (B + 1) N; omega
  have hsmall := hN (E + 1) hEN
  -- the bound at M = B (E + 1) + 1, with κ replaced by the integer k ≥ κ
  set M : ℝ := ((B * (E + 1) + 1 : ℕ) : ℝ) + 2 with hM
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; nlinarith
  have hMpos : 0 < M := by linarith
  have hfM : c / M ^ k ≤ f (B * (E + 1) + 1) := by
    calc c / M ^ k = c * M ^ (-(k : ℝ)) := by
          rw [Real.rpow_neg hMpos.le, Real.rpow_natCast, div_eq_mul_inv]
      _ ≤ c * M ^ (-κ) := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ ≤ f (B * (E + 1) + 1) := hf _
  -- M ≤ (B + 3)(E + 1), so M^k ≤ (B + 3)^k (E + 1)^k
  have hMle : M ≤ ((B : ℝ) + 3) * ((E : ℝ) + 1) := by
    rw [hM]; push_cast
    have : (0 : ℝ) ≤ E := by positivity
    nlinarith
  have hMk : M ^ k ≤ ((B : ℝ) + 3) ^ k * ((E : ℝ) + 1) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hMpos.le hMle k
  -- (E + 1)^k < δ · 2^(E+1)
  have h2pos : (0 : ℝ) < 2 ^ (E + 1) := by positivity
  have hsmall' : ((E : ℝ) + 1) ^ k < c / (((B : ℝ) + 3) ^ k * 2 ^ (B + 3)) * 2 ^ (E + 1) := by
    have := (div_lt_iff₀ h2pos).mp hsmall
    push_cast at this
    exact this
  have hB3 : (0 : ℝ) < ((B : ℝ) + 3) ^ k := by positivity
  -- so 2^(B+2) M^k < c 2^E, which is the claim
  have hkey : (2 : ℝ) ^ (B + 2) * M ^ k < c * 2 ^ E := by
    calc (2 : ℝ) ^ (B + 2) * M ^ k
        ≤ 2 ^ (B + 2) * (((B : ℝ) + 3) ^ k * ((E : ℝ) + 1) ^ k) := by gcongr
      _ < 2 ^ (B + 2) * (((B : ℝ) + 3) ^ k *
            (c / (((B : ℝ) + 3) ^ k * 2 ^ (B + 3)) * 2 ^ (E + 1))) := by gcongr
      _ = c * 2 ^ E := by
          field_simp
          ring
  have hMkpos : 0 < M ^ k := by positivity
  calc (2 : ℝ) ^ (B + 2) / 2 ^ E < c / M ^ k := by
        rw [div_lt_div_iff₀ (by positivity) hMkpos]
        linarith
    _ ≤ f (B * (E + 1) + 1) := hfM

end PtpLean
