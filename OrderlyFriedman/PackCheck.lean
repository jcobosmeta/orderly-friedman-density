/-
# Packed witnesses for `357…` in base 8: the checker

`Base8Counts` (`Cert8.lean`) needs 197,868 values with a witness each and lower bounds on 30.7
billion pairs `(x, U)` with `x ∤ U`. This file has the functions the kernel runs, and what they
prove about one chunk of witnesses; `PackCount.lean` puts the chunks together.

* A **witness** is 148 bits of one long number: the value `v` (64 bits), the length `L` of the
  piece, a tag `t` (`0`: not used as an `x`; otherwise `t ∣ v`), and a program, the expression in
  postfix order, 4 bits per symbol (`1`-`7`: a chunk of that many digits, `8` to `13`:
  `+ - × / ^` and unary minus). The digits are not stored: the position says which they are.
* `run` runs a program on a stack of fractions `n / d` (not reduced), `run_sound` turns a
  successful run into `Makes`.
* `notPowF`: not a perfect power, by a prime dividing `v` exactly once, or for each prime
  exponent `k` by a prime `q` with `v^((q-1)/k) mod q ≠ 0, 1` (Fermat), or by `notPowAt`.
* A **chunk** (`Ch`) is a run of witnesses of one phase with values in `[lo, hi)`, together with
  its counts by tag, packed by length; `Ch.ok` checks it all.
-/
import OrderlyFriedman.Cert
import OrderlyFriedman.Cert8.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

namespace OrderlyFriedman.Pack
open OrderlyFriedman Expr

/-! ### Running a program -/

/-- `cvT[h][k]`: the value of `k` digits of `357…` from phase `h`. -/
def cvT : List (List ℕ) :=
  [[0, 3, 29, 239, 1915, 15325, 122607, 980859], [0, 5, 47, 379, 3037, 24303, 194427, 1555421],
   [0, 7, 59, 477, 3823, 30587, 244701, 1957615]]

/-- The power `(n/d) ^ (m/e)` as a fraction, `(0, 0)` when the exponent is not an integer or the
power is undefined. The bases `1`, `-1`, `0` are apart: their exponents can be huge. -/
def powF (a c : ℤ × ℤ) : ℤ × ℤ :=
  let k := c.1 / c.2
  if k * c.2 = c.1 then
    if a.1 = a.2 then (1, 1)
    else if a.1 = -a.2 then (if k % 2 = 0 then (1, 1) else (-1, 1))
    else if a.1 = 0 then (if 0 < k then (0, 1) else (0, 0))
    else match k with
      | Int.ofNat m => (a.1 ^ m, a.2 ^ m)
      | Int.negSucc m => (a.2 ^ (m + 1), a.1 ^ (m + 1))
  else (0, 0)

/-- One binary symbol on two fractions (`(0, 0)` when undefined). -/
def binF (s : ℕ) (a c : ℤ × ℤ) : ℤ × ℤ :=
  bif Nat.beq s 8 then (a.1 * c.2 + c.1 * a.2, a.2 * c.2)
  else bif Nat.beq s 9 then (a.1 * c.2 - c.1 * a.2, a.2 * c.2)
  else bif Nat.beq s 10 then (a.1 * c.1, a.2 * c.2)
  else bif Nat.beq s 11 then (a.1 * c.2, a.2 * c.1)
  else bif Nat.beq s 12 then powF a c
  else (0, 0)

/-- Run the program `c` (lowest 4 bits first) from phase `h`, with `pos` digits read and the
stack `st`; at the end the piece must have length `L` and value `v`. -/
def run (h L v : ℕ) : ℕ → ℕ → ℕ → List (ℤ × ℤ) → Bool
  | 0, _, _, _ => false
  | f + 1, c, pos, st =>
    bif Nat.beq (c % 16) 0 then
      match st with
      | [q] => Nat.beq pos L && decide (q.1 = v * q.2)
      | _ => false
    else bif Nat.blt (c % 16) 8 then
      run h L v f (c / 16) (pos + c % 16)
        ((((cvT.getD ((h + pos) % 3) []).getD (c % 16) 0 : ℕ), 1) :: st)
    else bif Nat.beq (c % 16) 13 then
      match st with
      | q :: st => run h L v f (c / 16) pos ((-q.1, q.2) :: st)
      | _ => false
    else
      match st with
      | q2 :: q1 :: st =>
        let r := binF (c % 16) q1 q2
        if r.2 = 0 then false else run h L v f (c / 16) pos (r :: st)
      | _ => false

/-- The piece of phase `h`, length `L`. -/
abbrev pc (h L : ℕ) : List ℕ := piece pat8 h L

theorem pc_add (h a c : ℕ) : pc h (a + c) = pc h a ++ pc ((h + a) % 3) c := piece_add pat8 h a c

theorem cvT_makes : ∀ h < 3, ∀ k < 8, 0 < k →
    Makes 8 (pc h k) ((cvT.getD h []).getD k 0 : ℕ) := by
  have hv : ∀ h < 3, ∀ k < 8, 0 < k → ValidChunk 8 (pc h k) ∧
      chunkValue 8 (pc h k) = (cvT.getD h []).getD k 0 := by decide +kernel
  intro h hh k hk h0
  obtain ⟨h1, h2⟩ := hv h hh k hk h0
  rw [← h2]; exact Makes.chunk h1

/-- What the stack means: from the top, fractions made by consecutive pieces ending at `pos`. -/
def SI (h : ℕ) : ℕ → List (ℤ × ℤ) → Prop
  | pos, [] => pos = 0
  | pos, q :: st => ∃ a k, a + k = pos ∧ q.2 ≠ 0 ∧
      Makes 8 (pc ((h + a) % 3) k) ((q.1 : ℚ) / q.2) ∧ SI h a st

theorem Makes.zpow {s t : List ℕ} {x : ℚ} {k : ℤ} (hs : Makes 8 s x) (ht : Makes 8 t (k : ℚ))
    (h0 : x ≠ 0 ∨ 0 < k) : Makes 8 (s ++ t) (x ^ k) := by
  obtain ⟨e, hd, he⟩ := hs
  obtain ⟨f, hf, hf'⟩ := ht
  refine ⟨.pow e f, by simp [digits, hd, hf], ?_⟩
  simp only [eval, he, hf']
  simp [h0]

theorem powF_sound {s t : List ℕ} {a c : ℤ × ℤ} (ha : a.2 ≠ 0) (hc : c.2 ≠ 0)
    (hs : Makes 8 s ((a.1 : ℚ) / a.2)) (ht : Makes 8 t ((c.1 : ℚ) / c.2))
    (hr : (powF a c).2 ≠ 0) :
    Makes 8 (s ++ t) (((powF a c).1 : ℚ) / (powF a c).2) := by
  have haq : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha
  have hcq : (c.2 : ℚ) ≠ 0 := by exact_mod_cast hc
  unfold powF at hr ⊢
  simp only at hr ⊢
  split_ifs at hr ⊢ with hk h1 h2 h3 h4 h5
  all_goals try exact absurd rfl hr
  all_goals
    have hkq : ((c.1 : ℚ) / c.2) = ((c.1 / c.2 : ℤ) : ℚ) := by
      rw [div_eq_iff hcq]; exact_mod_cast hk.symm
    rw [hkq] at ht
  · have hx : (a.1 : ℚ) / a.2 = 1 := by rw [h1]; exact div_self haq
    rw [hx] at hs
    simpa using Makes.zpow hs ht (Or.inl one_ne_zero)
  · have hx : (a.1 : ℚ) / a.2 = -1 := by rw [h2]; push_cast; rw [neg_div, div_self haq]
    rw [hx] at hs
    have := Makes.zpow hs ht (Or.inl (by norm_num))
    rw [Even.neg_one_zpow (Int.even_iff.mpr h3)] at this
    simpa using this
  · have hx : (a.1 : ℚ) / a.2 = -1 := by rw [h2]; push_cast; rw [neg_div, div_self haq]
    rw [hx] at hs
    have := Makes.zpow hs ht (Or.inl (by norm_num))
    rw [Odd.neg_one_zpow (Int.odd_iff.mpr (by omega))] at this
    simpa using this
  · rw [h4] at hs
    have := Makes.zpow hs ht (Or.inr h5)
    rw [show ((0 : ℤ) : ℚ) / a.2 = 0 by simp, zero_zpow _ (by omega)] at this
    simpa using this
  · have hx : (a.1 : ℚ) / a.2 ≠ 0 := div_ne_zero (by exact_mod_cast h4) haq
    have hz := Makes.zpow hs ht (Or.inl hx)
    generalize c.1 / c.2 = k at hz ⊢
    cases k with
    | ofNat m => simpa [div_pow] using hz
    | negSucc m =>
      rw [zpow_negSucc, div_pow, inv_div] at hz
      simpa using hz

theorem binF_sound {s t : List ℕ} {o : ℕ} {a c : ℤ × ℤ} (ha : a.2 ≠ 0) (hc : c.2 ≠ 0)
    (hs : Makes 8 s ((a.1 : ℚ) / a.2)) (ht : Makes 8 t ((c.1 : ℚ) / c.2))
    (hr : (binF o a c).2 ≠ 0) :
    Makes 8 (s ++ t) (((binF o a c).1 : ℚ) / (binF o a c).2) := by
  have haq : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha
  have hcq : (c.2 : ℚ) ≠ 0 := by exact_mod_cast hc
  unfold binF at hr ⊢
  simp only [cond_eq_ite] at hr ⊢
  split_ifs at hr ⊢
  · convert hs.add ht using 1
    push_cast; field_simp
  · convert hs.sub ht using 1
    push_cast; field_simp
  · convert hs.mul ht using 1
    push_cast; field_simp
  · have h1 : c.1 ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have h1q : (c.1 : ℚ) ≠ 0 := by exact_mod_cast h1
    convert hs.div ht (div_ne_zero h1q hcq) using 1
    push_cast; field_simp
  · exact powF_sound ha hc hs ht hr
  · exact absurd rfl hr

theorem run_sound {h L v : ℕ} (hh : h < 3) : ∀ (f c pos : ℕ) (st : List (ℤ × ℤ)), SI h pos st →
    run h L v f c pos st = true → Makes 8 (pc h L) (v : ℚ)
  | 0, _, _, _, _, hr => by simp [run] at hr
  | f + 1, c, pos, st, hS, hr => by
    unfold run at hr
    simp only [cond_eq_ite] at hr
    by_cases h0 : Nat.beq (c % 16) 0 = true
    · rw [ite_eq_left h0] at hr
      match st, hS, hr with
      | [q], hS, hr =>
        obtain ⟨a, k, hak, hq, hm, ha0⟩ := hS
        simp only [SI] at ha0
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hr
        obtain ⟨hp, hv⟩ := hr
        have hqq : (q.2 : ℚ) ≠ 0 := by exact_mod_cast hq
        have hk : k = L := by omega
        rw [ha0, hk, Nat.add_zero, Nat.mod_eq_of_lt hh] at hm
        have : (q.1 : ℚ) / q.2 = v := by rw [div_eq_iff hqq]; exact_mod_cast hv
        rwa [this] at hm
      | [], _, hr => simp at hr
      | _ :: _ :: _, _, hr => simp at hr
    rw [ite_eq_right h0] at hr
    by_cases h8 : Nat.blt (c % 16) 8 = true
    · rw [ite_eq_left h8] at hr
      refine run_sound hh f _ _ _ ?_ hr
      have hk0 : 0 < c % 16 := by
        rcases Nat.eq_zero_or_pos (c % 16) with h | h
        · rw [h] at h0; exact absurd rfl h0
        · exact h
      have hk8 : c % 16 < 8 := by simpa [Nat.blt_eq] using h8
      refine ⟨pos, c % 16, rfl, one_ne_zero, ?_, hS⟩
      have := cvT_makes ((h + pos) % 3) (Nat.mod_lt _ (by norm_num)) _ hk8 hk0
      simpa using this
    rw [ite_eq_right h8] at hr
    by_cases h13 : Nat.beq (c % 16) 13 = true
    · rw [ite_eq_left h13] at hr
      match st, hS, hr with
      | q :: st, hS, hr =>
        refine run_sound hh f _ _ _ ?_ hr
        obtain ⟨a, k, hak, hq, hm, hS⟩ := hS
        refine ⟨a, k, hak, hq, ?_, hS⟩
        have := hm.neg
        simpa [neg_div] using this
      | [], _, hr => simp at hr
    · rw [ite_eq_right h13] at hr
      match st, hS, hr with
      | q2 :: q1 :: st, hS, hr =>
        obtain ⟨a2, k2, hak2, hq2, hm2, a1, k1, hak1, hq1, hm1, hS⟩ := hS
        simp only at hr
        split_ifs at hr with hz
        refine run_sound hh f _ _ _ ?_ hr
        refine ⟨a1, k1 + k2, by omega, hz, ?_, hS⟩
        rw [pc_add, Nat.mod_add_mod, show h + a1 + k1 = h + a2 by omega]
        exact binF_sound hq1 hq2 hm1 hm2 hz
      | [_], _, hr => simp at hr
      | [], _, hr => simp at hr

/-! ### Not a perfect power -/

/-- `p ∣ v` but `p² ∤ v`. -/
def onceDiv (v p : ℕ) : Bool := Nat.beq (v % p) 0 && !Nat.beq (v % (p * p)) 0

/-- `v^((q-1)/k) mod q` is neither `0` nor `1` (`q = k e + 1`): no `k`-th power. -/
def fermatNo (v k e : ℕ) : Bool := Nat.blt 1 (v ^ e % (k * e + 1))

/-- For each prime `k < 64`, exponents `e` with `k e + 1` prime. -/
def fermatE : List (ℕ × List ℕ) :=
  [(2, [1, 2, 3, 5, 6, 8, 9, 11, 14, 15]), (3, [2, 4, 6, 10, 12, 14, 20]), (5, [2, 6, 8, 12]),
   (7, [4, 6, 10, 16]), (11, [2, 6, 8, 18]), (13, [4, 6, 10]), (17, [6, 8, 14]),
   (19, [10, 12, 22]), (23, [2, 6, 12]), (29, [2, 8, 12]), (31, [10, 12, 22]), (37, [4, 6, 16]),
   (41, [2, 18, 20]), (43, [4, 10, 22]), (47, [6, 14, 20]), (53, [2, 14, 20]), (59, [12, 14, 18]),
   (61, [6, 12, 16])]

def notPowF (v : ℕ) : Bool :=
  onceDiv v 2 || (onceDiv v 3 || (onceDiv v 5 || (onceDiv v 7 || (onceDiv v 11 || (onceDiv v 13 ||
    fermatE.all fun q => q.2.any (fermatNo v q.1) || notPowAt v q.1)))))

theorem onceDiv_spec {v p : ℕ} (hp : p.Prime) (h : onceDiv v p = true) :
    ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ v := by
  rintro c k hk rfl
  simp only [onceDiv, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hc : p ∣ c := hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h1)
  have : p * p ∣ c ^ k := by
    rw [← pow_two]; exact (pow_dvd_pow_of_dvd hc 2).trans (pow_dvd_pow c hk)
  rw [Nat.mod_eq_zero_of_dvd this] at h2
  exact absurd h2 (by decide)

theorem fermatE_prime : ∀ q ∈ fermatE, ∀ e ∈ q.2, (q.1 * e + 1).Prime := by decide +kernel

theorem fermatNo_spec {v k e : ℕ} (hq : (k * e + 1).Prime) (h : fermatNo v k e = true) (c : ℕ) :
    c ^ k ≠ v := by
  rintro rfl
  have h : 1 < (c ^ k) ^ e % (k * e + 1) := by simpa [fermatNo, Nat.blt_eq] using h
  rw [← pow_mul] at h
  by_cases hd : k * e + 1 ∣ c
  · have hke : k * e ≠ 0 := by
      intro h0; rw [h0] at hq; exact absurd hq (by decide)
    rw [Nat.mod_eq_zero_of_dvd (hd.trans (dvd_pow_self c hke))] at h
    omega
  · have hco : Nat.Coprime c (k * e + 1) := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hd).symm
    have := Nat.ModEq.pow_totient hco
    rw [Nat.totient_prime hq, Nat.add_sub_cancel] at this
    have h1 : c ^ (k * e) % (k * e + 1) = 1 % (k * e + 1) := this
    have := Nat.mod_le 1 (k * e + 1)
    omega

theorem notPowAt_spec {x p : ℕ} (hp : p ≠ 0) (h : notPowAt x p = true) {c : ℕ} (hc : 2 ≤ c) :
    c ^ p ≠ x := by
  rintro hx
  simp only [notPowAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hlt | ⟨hlo, hhi⟩
  · have := Nat.pow_le_pow_left hc p; omega
  · generalize rootSearch x p 80 0 (2 ^ (nbits 80 x / p + 1)) = r at hlo hhi
    rw [← hx] at hlo hhi
    have h1 : r < c := (Nat.pow_lt_pow_iff_left hp).mp hlo
    have h2 : c < r + 1 := (Nat.pow_lt_pow_iff_left hp).mp hhi
    omega

theorem fermatE_all : ∀ p ∈ smallPrimes, ∃ q ∈ fermatE, q.1 = p := by decide +kernel

theorem notPowF_spec {v : ℕ} (h : notPowF v = true) (h2 : 2 ≤ v) (h64 : v < 2 ^ 64) :
    ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ v := by
  simp only [notPowF, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h
  · exact onceDiv_spec (by norm_num) h
  · exact onceDiv_spec (by norm_num) h
  · exact onceDiv_spec (by norm_num) h
  · exact onceDiv_spec (by norm_num) h
  · exact onceDiv_spec (by norm_num) h
  · exact onceDiv_spec (by norm_num) h
  intro c k hk hck
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hpk : k.minFac ∣ k := Nat.minFac_dvd k
  generalize k.minFac = p at hp hpk
  obtain ⟨m, rfl⟩ := hpk
  have hc' : (c ^ m) ^ p = v := by rw [← pow_mul, mul_comm m p, hck]
  generalize c ^ m = d at hc'
  have hd2 : 2 ≤ d := by
    by_contra hlt
    obtain h0 | h1 : d = 0 ∨ d = 1 := by omega
    · rw [h0, zero_pow hp.ne_zero] at hc'; omega
    · rw [h1, one_pow] at hc'; omega
  have hp64 : p < 64 := by
    by_contra hge
    have h1 : 2 ^ 64 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := Nat.pow_le_pow_left hd2 p
    omega
  obtain ⟨q, hq, rfl⟩ := fermatE_all p (mem_smallPrimes p hp64 hp)
  have := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true, List.any_eq_true] at this
  rcases this with ⟨e, he, hf⟩ | hn
  · exact fermatNo_spec (fermatE_prime q hq e he) hf d hc'
  · exact notPowAt_spec hp.ne_zero hn hd2 hc'

/-! ### Chunks -/

/-- A witness without its program: value, length, tag. -/
structure Ent where
  v : ℕ
  L : ℕ
  t : ℕ

/-- The fields of 148 bits. -/
def ent (e : ℕ) : Ent := ⟨e % 2 ^ 64, e / 2 ^ 64 % 16, e / 2 ^ 68 % 256⟩

/-- The `n` witnesses packed in `N`. -/
def dec : ℕ → ℕ → List Ent
  | 0, _ => []
  | n + 1, N => ent (N % 2 ^ 148) :: dec n (N / 2 ^ 148)

/-- One witness of phase `h`, except its range. -/
def entOk (h e : ℕ) : Bool :=
  Nat.ble 1 (ent e).L && Nat.blt (ent e).L 8 && run h (ent e).L (ent e).v 20 (e / 2 ^ 76) 0 [] &&
    (Nat.beq (ent e).t 0 ||
      (Nat.beq ((ent e).v % (ent e).t) 0 && (Nat.ble 2 (ent e).v && notPowF (ent e).v)))

/-- All witnesses in order, with values in `[lo, hi)`. -/
def chk (h hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, N, lo => entOk h (N % 2 ^ 148) && (Nat.ble lo (ent (N % 2 ^ 148)).v &&
      (Nat.blt (ent (N % 2 ^ 148)).v hi &&
        chk h hi n (N / 2 ^ 148) ((ent (N % 2 ^ 148)).v + 1)))

/-- What a checked witness of phase `h` gives. -/
def Good (h : ℕ) (e : Ent) : Prop :=
  1 ≤ e.L ∧ e.L < 8 ∧ Makes 8 (pc h e.L) (e.v : ℚ) ∧
    (e.t ≠ 0 → e.t ∣ e.v ∧ 2 ≤ e.v ∧ (e.v < 2 ^ 64 → ∀ c k : ℕ, 2 ≤ k → c ^ k ≠ e.v))

theorem entOk_spec {h e : ℕ} (hh : h < 3) (hok : entOk h e = true) : Good h (ent e) := by
  simp only [entOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq,
    Nat.ble_eq] at hok
  obtain ⟨⟨⟨hL1, hL⟩, hr⟩, ht⟩ := hok
  refine ⟨hL1, hL, run_sound hh _ _ _ _ (show SI h 0 [] from rfl) hr, fun h0 => ?_⟩
  rcases ht with ht | ⟨hd, h2, hn⟩
  · exact absurd ht h0
  · exact ⟨Nat.dvd_of_mod_eq_zero hd, h2, notPowF_spec hn h2⟩

theorem chk_spec {h hi : ℕ} (hh : h < 3) : ∀ (n N lo : ℕ), chk h hi n N lo = true →
    (∀ e ∈ dec n N, Good h e ∧ lo ≤ e.v ∧ e.v < hi) ∧ (dec n N).Pairwise (fun a c => a.v < c.v)
  | 0, _, _, _ => by simp [dec]
  | n + 1, N, lo, hc => by
    simp only [chk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨ih1, ih2⟩ := chk_spec hh n _ _ h4
    simp only [dec, List.mem_cons, List.pairwise_cons, forall_eq_or_imp]
    refine ⟨⟨⟨entOk_spec hh h1, h2, h3⟩, fun e he => ?_⟩, fun e he => ?_, ih2⟩
    · obtain ⟨a, c, d⟩ := ih1 e he; exact ⟨a, by omega, d⟩
    · obtain ⟨a, c, d⟩ := ih1 e he; omega

/-- The tags. -/
def TS : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 47, 59]

/-- The radix of the packed counts. -/
def B : ℕ := 2 ^ 40

/-- `Σ B^(m (7 - L))` over the entries that pass `q`: their numbers by length, packed. -/
def wsum (m : ℕ) (q : Ent → Bool) : List Ent → ℕ
  | [] => 0
  | e :: l => bif q e then wsum m q l + B ^ (m * (7 - e.L)) else wsum m q l

/-- The entries used as `u` that `t` divides. -/
def qu (t : ℕ) (e : Ent) : Bool := Nat.beq (e.v % t) 0 && Nat.ble 2 e.v
/-- The entries used as `x` with tag `t`. -/
def qx (t : ℕ) (e : Ent) : Bool := Nat.beq e.t t
def qz (e : Ent) : Bool := Nat.ble 73 e.v

/-- A chunk: `n` witnesses of phase `h` packed in `N`, values in `[lo, hi)`, and their counts:
by tag for `u` and `x`, and for all values and those `≥ 73`. -/
structure Ch where
  h : ℕ
  lo : ℕ
  hi : ℕ
  n : ℕ
  N : ℕ
  su : List ℕ
  sx : List ℕ
  sa : ℕ
  sz : ℕ

def Ch.E (c : Ch) : List Ent := dec c.n c.N

/-- Equality of lists of numbers. -/
def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, c :: t => Nat.beq a c && leq s t
  | _, _ => false

theorem leq_spec : ∀ {s t : List ℕ}, leq s t = true → s = t
  | [], [], _ => rfl
  | a :: s, c :: t, h => by
    simp only [leq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, leq_spec h.2]
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h

def Ch.ok (c : Ch) : Bool :=
  Nat.blt c.h 3 && chk c.h c.hi c.n c.N c.lo &&
    leq c.su (TS.map fun t => wsum 7 (qu t) c.E) && leq c.sx (TS.map fun t => wsum 1 (qx t) c.E) &&
    Nat.beq c.sa (wsum 1 (fun _ => true) c.E) && Nat.beq c.sz (wsum 1 qz c.E)

/-- What a checked chunk gives. -/
structure Ch.Valid (c : Ch) : Prop where
  h3 : c.h < 3
  good : ∀ e ∈ c.E, Good c.h e ∧ c.lo ≤ e.v ∧ e.v < c.hi
  sorted : c.E.Pairwise fun a d => a.v < d.v
  su : c.su = TS.map fun t => wsum 7 (qu t) c.E
  sx : c.sx = TS.map fun t => wsum 1 (qx t) c.E
  sa : c.sa = wsum 1 (fun _ => true) c.E
  sz : c.sz = wsum 1 qz c.E

theorem Ch.ok_spec {c : Ch} (h : c.ok = true) : c.Valid := by
  simp only [Ch.ok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨g1, g2⟩ := chk_spec h1 _ _ _ h2
  exact ⟨h1, g1, g2, leq_spec h3, leq_spec h4, h5, h6⟩

end OrderlyFriedman.Pack
