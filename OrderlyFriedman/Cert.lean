/-
# Checking a tower certificate

A certificate is a list of witnesses `⟨L, x, e⟩` per phase: the piece of phase `h` and length `L`
makes `x` by the expression `e`. `Witness.ok` checks one witness with plain computations the
kernel can run: the digits of `e`, its value, `x ≥ 2`, and that `x` is not a perfect power
(`notPow`: `x < 2^64`, and for each prime `k < 64` an integer `r` with `r^k < x < (r+1)^k`, found by
bisection). `strictInc` checks that a phase's values are strictly increasing, hence distinct.

`TowerCert.ofWitnesses` turns lists that pass these checks into a `TowerCert`. The checks are
all the trust there is: an external program only proposes the witnesses.
-/
import OrderlyFriedman.Towers

namespace OrderlyFriedman
open Expr

/-- The piece of phase `h` and length `L` makes `x` by the expression `e`. -/
structure Witness where
  L : ℕ
  x : ℕ
  e : Expr

/-! ### The checks -/

/-- `e` has the value `x`. -/
def evalIs (b : ℕ) (e : Expr) (x : ℕ) : Bool :=
  match e.eval b with
  | some q => q == (x : ℚ)
  | none => false

/-- Bisection for the integer `k`-th root of `x` between `lo` and `hi` (fuel `f`). The result
isn't trusted: `notPowAt` checks it. -/
def rootSearch (x k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ k ≤ x then rootSearch x k f ((lo + hi) / 2) hi
    else rootSearch x k f lo ((lo + hi) / 2)

/-- The number of binary digits of `x` (fuel `f`). -/
def nbits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else nbits f (x / 2) + 1

/-- `x` is not a `k`-th power of an integer ≥ 2: either `x < 2^k`, or some `r` has
`r^k < x < (r+1)^k`. -/
def notPowAt (x k : ℕ) : Bool :=
  decide (x < 2 ^ k) ||
    (let r := rootSearch x k 80 0 (2 ^ (nbits 80 x / k + 1))
     decide (r ^ k < x) && decide (x < (r + 1) ^ k))

/-- The primes below 64. -/
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

/-- `x < 2^64` and `x` is not a `k`-th power for any prime `k < 64`. -/
def notPow (x : ℕ) : Bool := decide (x < 2 ^ 64) && smallPrimes.all (notPowAt x)

/-- One witness of phase `h` checks out. -/
def Witness.ok (b : ℕ) (p : List ℕ) (h : ℕ) (w : Witness) : Bool :=
  (w.e.digits == piece p h w.L) && evalIs b w.e w.x && decide (2 ≤ w.x) && notPow w.x

/-- A strictly increasing list. -/
def strictInc : List ℕ → Bool
  | a :: b :: t => decide (a < b) && strictInc (b :: t)
  | _ => true

/-! ### What the checks prove -/

theorem evalIs_spec {b : ℕ} {e : Expr} {x : ℕ} (h : evalIs b e x = true) :
    e.eval b = some (x : ℚ) := by
  unfold evalIs at h
  split at h
  · rename_i q hq
    rw [hq, beq_iff_eq.mp h]
  · exact absurd h (by simp)

theorem mem_smallPrimes : ∀ p < 64, p.Prime → p ∈ smallPrimes := by
  decide +kernel

theorem notPow_spec {x : ℕ} (h : notPow x = true) (hx : 2 ≤ x) :
    ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ x := by
  intro c k hk hck
  simp only [notPow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h64, hall⟩ := h
  -- a prime factor p of k: x is a p-th power too
  set p := k.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  set c' := c ^ (k / p) with hc'def
  have hc' : c' ^ p = x := by
    rw [hc'def, ← pow_mul, Nat.div_mul_cancel hpk, hck]
  have hc'2 : 2 ≤ c' := by
    by_contra hlt
    obtain h0 | h1 : c' = 0 ∨ c' = 1 := by omega
    · rw [h0, zero_pow hp.ne_zero] at hc'; omega
    · rw [h1, one_pow] at hc'; omega
  have hp2 : 2 ^ p ≤ x := hc' ▸ Nat.pow_le_pow_left hc'2 p
  have hp64 : p < 64 := by
    by_contra hge
    have : 2 ^ 64 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hat := hall p (mem_smallPrimes p hp64 hp)
  simp only [notPowAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hat
  rcases hat with hlt | ⟨hlo, hhi⟩
  · omega
  · set r := rootSearch x p 80 0 (2 ^ (nbits 80 x / p + 1))
    rw [← hc'] at hlo hhi
    have h1 : r < c' := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hlo
    have h2 : c' < r + 1 := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hhi
    omega

theorem strictInc_pairwise : ∀ {l : List ℕ}, strictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictInc_pairwise h.2
    refine List.Pairwise.cons ?_ ih
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih ha')

/-! ### From checked lists to a certificate -/

/-- The values of length `L` among the witnesses `ws`. -/
def valuesOfLength (ws : List Witness) (L : ℕ) : List ℕ :=
  (ws.filter (·.L == L)).map (·.x)

theorem mem_valuesOfLength {ws : List Witness} {L x : ℕ} :
    x ∈ valuesOfLength ws L ↔ ∃ w ∈ ws, w.L = L ∧ w.x = x := by
  simp [valuesOfLength, and_assoc]

/-- Lists of witnesses that pass the checks give a tower certificate. -/
def TowerCert.ofWitnesses (b : ℕ) (p : List ℕ) (W : ℕ → List Witness) (Q : ℕ → ℕ → ℕ)
    (M : ℕ) (hok : ∀ h, (W h).all (Witness.ok b p h) = true)
    (hsort : ∀ h, strictInc ((W h).map (·.x)) = true)
    (hQ : ∀ h L, 1 ≤ L → L ≤ M → Q h L ≤ (valuesOfLength (W h) L).length) :
    TowerCert b p where
  X h L := (valuesOfLength (W h) L).toFinset
  Q := Q
  maxLen := M
  Q_le h L h1 h2 := by
    have hnd : (valuesOfLength (W h) L).Nodup := by
      have hsub := (List.filter_sublist (p := fun w : Witness => w.L == L) (l := W h)).map
        (fun w : Witness => w.x)
      exact ((strictInc_pairwise (hsort h)).imp (fun hlt => ne_of_lt hlt)).sublist hsub
    rw [List.toFinset_card_of_nodup hnd]
    exact hQ h L h1 h2
  makes h L x hx := by
    obtain ⟨w, hw, hL, hxw⟩ := mem_valuesOfLength.mp (List.mem_toFinset.mp hx)
    have hw' := List.all_eq_true.mp (hok h) w hw
    simp only [Witness.ok, Bool.and_eq_true, beq_iff_eq] at hw'
    refine ⟨w.e, ?_, ?_⟩
    · rw [hw'.1.1.1, hL]
    · rw [← hxw]; exact evalIs_spec hw'.1.1.2
  two_le h L x hx := by
    obtain ⟨w, hw, -, hxw⟩ := mem_valuesOfLength.mp (List.mem_toFinset.mp hx)
    have hw' := List.all_eq_true.mp (hok h) w hw
    simp only [Witness.ok, Bool.and_eq_true, decide_eq_true_eq] at hw'
    rw [← hxw]; exact hw'.1.2
  not_pow h L x hx := by
    obtain ⟨w, hw, -, hxw⟩ := mem_valuesOfLength.mp (List.mem_toFinset.mp hx)
    have hw' := List.all_eq_true.mp (hok h) w hw
    simp only [Witness.ok, Bool.and_eq_true, decide_eq_true_eq] at hw'
    rw [← hxw]; exact notPow_spec hw'.2 hw'.1.2
  disjoint h L L' x hx hx' := by
    obtain ⟨w, hw, hL, hxw⟩ := mem_valuesOfLength.mp (List.mem_toFinset.mp hx)
    obtain ⟨w', hw', hL', hxw'⟩ := mem_valuesOfLength.mp (List.mem_toFinset.mp hx')
    have hnd : ((W h).map (·.x)).Nodup :=
      (strictInc_pairwise (hsort h)).imp (fun hlt => ne_of_lt hlt)
    have := List.inj_on_of_nodup_map hnd hw hw' (hxw.trans hxw'.symm)
    rw [← hL, ← hL', this]

end OrderlyFriedman
