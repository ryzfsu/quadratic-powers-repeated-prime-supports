/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.TraceSupport

@[expose] public section

set_option warningAsError true

namespace LSE

/-- The odd-index Lehmer factor at index 2m+1, in the primitive coordinates A and B. -/
def oddLehmer {R : Type*} [CommRing R] (A B : R) : ℕ → R
  | 0 => 1
  | 1 => A - B
  | m + 2 => (A - 2 * B) * oddLehmer A B (m + 1) - B ^ 2 * oddLehmer A B m

private theorem oddLehmer_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : R) (m : ℕ) :
    f (oddLehmer A B m) = oddLehmer (f A) (f B) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp [oddLehmer]
  | more m hm hm1 => simp [oddLehmer, hm, hm1, map_ofNat]

private theorem oddLehmer_unit_invariant {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    oddLehmer (x + 2) 1 (m + 1) ^ 2 + oddLehmer (x + 2) 1 m ^ 2 -
      x * oddLehmer (x + 2) 1 (m + 1) * oddLehmer (x + 2) 1 m = x + 2 := by
  induction m with
  | zero => simp only [oddLehmer]; ring
  | succ m hm =>
      change oddLehmer (x + 2) 1 (m + 2) ^ 2 + oddLehmer (x + 2) 1 (m + 1) ^ 2 -
        x * oddLehmer (x + 2) 1 (m + 2) * oddLehmer (x + 2) 1 (m + 1) = x + 2
      rw [oddLehmer]
      linear_combination hm

theorem tracePolynomial_odd_factor {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    tracePolynomial x (2 * m + 1) = 2 + (x - 2) * oddLehmer (x + 2) 1 m ^ 2 := by
  have pair (n : ℕ) :
      tracePolynomial x (2 * n + 1) = 2 + (x - 2) * oddLehmer (x + 2) 1 n ^ 2 ∧
      tracePolynomial x (2 * n + 2) =
        2 + (x - 2) * (oddLehmer (x + 2) 1 (n + 1) * oddLehmer (x + 2) 1 n + 1) := by
    induction n with
    | zero =>
        norm_num [tracePolynomial, oddLehmer]
        ring
    | succ n hn =>
        obtain ⟨hodd, heven⟩ := hn
        have hodd' : tracePolynomial x (2 * (n + 1) + 1) =
            2 + (x - 2) * oddLehmer (x + 2) 1 (n + 1) ^ 2 := by
          have hi : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
          rw [hi, tracePolynomial, show 2 * n + 1 + 1 = 2 * n + 2 by omega, heven, hodd]
          linear_combination -(x - 2) * oddLehmer_unit_invariant x n
        refine ⟨hodd', ?_⟩
        have hi : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
        rw [hi, tracePolynomial, show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega, hodd', heven]
        rw [show n + 1 + 1 = n + 2 by omega, oddLehmer]
        ring
  exact (pair m).1

private theorem oddLehmer_scale (A B : ℚ) (hB : B ≠ 0) (m : ℕ) :
    oddLehmer A B m = B ^ m * oddLehmer (A / B) 1 m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one =>
      simp only [oddLehmer, pow_one]
      field_simp
  | more m h0 h1 =>
      rw [oddLehmer, oddLehmer, h0, h1]
      simp only [one_pow, pow_succ]
      field_simp

theorem traceDiscriminant_odd_lehmer (A B : ℤ) (hB : B ≠ 0) (m : ℕ) :
    (2 - tracePolynomial ((A : ℚ) / B - 2) (2 * m + 1)) / 4 =
      (-(A - 4 * B) * oddLehmer A B m ^ 2 : ℤ) / ((4 * B ^ (2 * m + 1) : ℤ) : ℚ) := by
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  rw [tracePolynomial_odd_factor]
  rw [show (A : ℚ) / B - 2 + 2 = (A : ℚ) / B by ring]
  push_cast
  rw [show (↑(oddLehmer A B m) : ℚ) = oddLehmer (A : ℚ) (B : ℚ) m from oddLehmer_map (Int.castRingHom ℚ) A B m]
  rw [oddLehmer_scale _ _ hBq]
  rw [pow_succ (↑B : ℚ) (2 * m), pow_mul (↑B : ℚ), mul_pow]
  field_simp
  ring


private theorem oddLehmer_at_zero_mem {R : Type*} [CommRing R] (B : R) (m : ℕ) :
    oddLehmer (4 * B) B m = (2 * (m : R) + 1) * B ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp only [oddLehmer, Nat.cast_one, pow_one]; ring
  | more m h0 h1 =>
      rw [oddLehmer, h0, h1]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
      ring

private theorem oddLehmer_at_square_zero {R : Type*} [CommRing R]
    (B M : R) (hM : M ^ 2 = 0) (m : ℕ) :
    6 * B * oddLehmer (M + 4 * B) B m =
      6 * (2 * (m : R) + 1) * B ^ (m + 1) +
        (m : R) * ((m : R) + 1) * (2 * (m : R) + 1) * M * B ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp only [oddLehmer, Nat.cast_one, pow_one]; ring
  | more m h0 h1 =>
      calc
        6 * B * oddLehmer (M + 4 * B) B (m + 2) =
            (M + 2 * B) * (6 * B * oddLehmer (M + 4 * B) B (m + 1)) -
              B ^ 2 * (6 * B * oddLehmer (M + 4 * B) B m) := by
                rw [oddLehmer]
                ring
        _ = _ := by
            rw [h0, h1]
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
            linear_combination (((m : R) + 1) * ((m : R) + 2) * (2 * (m : R) + 3) *
              (B ^ m * B)) * hM

private theorem oddLehmer_at_B_zero {R : Type*} [CommRing R] (A : R) (m : ℕ) :
    oddLehmer A 0 m = A ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp [oddLehmer]
  | more m h0 h1 => simp [oddLehmer, h0, h1, pow_succ, mul_comm]

private theorem oddLehmer_two_odd (m : ℕ) :
    oddLehmer (1 : ZMod 2) 1 m = if m % 3 = 1 then 0 else 1 := by
  have hperiod (i : ℕ) :
      oddLehmer (1 : ZMod 2) 1 (i + 3) = oddLehmer 1 1 i := by
    rw [show i + 3 = (i + 1) + 2 by omega, oddLehmer, oddLehmer]
    have h : (2 : ZMod 2) = 0 := by decide
    simp [h]
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : m < 3
      · interval_cases m <;> decide
      · obtain ⟨i, rfl⟩ : ∃ i, m = i + 3 := ⟨m - 3, by omega⟩
        rw [hperiod, ih _ (by omega), show (i + 3) % 3 = i % 3 by omega]

private theorem oddLehmer_two_ne_zero (A B : ZMod 2)
    (hAB : A ≠ 0 ∨ B ≠ 0) (m : ℕ) (hm : ¬3 ∣ 2 * m + 1) :
    oddLehmer A B m ≠ 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h11 (n : ℕ) : oddLehmer (0 : ZMod 2) 1 n = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => decide
    | more n h0 h1 =>
        rw [oddLehmer, h0, h1]
        decide
  fin_cases A <;> fin_cases B
  · exact False.elim (hAB.elim (fun h => h rfl) (fun h => h rfl))
  · change oddLehmer (0 : ZMod 2) 1 m ≠ 0
    rw [h11]
    exact h10
  · change oddLehmer (1 : ZMod 2) 0 m ≠ 0
    simp [oddLehmer_at_B_zero]
  · change oddLehmer (1 : ZMod 2) 1 m ≠ 0
    have hr : m % 3 ≠ 1 := by
      intro hr
      apply hm
      omega
    simp only [oddLehmer_two_odd, hr, ite_false]
    exact h10

private theorem abs_dvd_iff (q : ℕ) (a : ℤ) :
    (q : ℤ) ∣ a ↔ q ∣ a.natAbs := by
  simpa only [Int.natAbs_natCast] using
    (Int.natAbs_dvd_natAbs (a := (q : ℤ)) (b := a)).symm

private theorem integer_prime (q : ℕ) (hq : q.Prime) : Prime (q : ℤ) := by
  simpa [Int.prime_iff_natAbs_prime] using hq

private theorem not_dvd_B_of_dvd_oddLehmer {q : ℕ} (hq : q.Prime)
    {A B : ℤ} (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ)
    (hd : (q : ℤ) ∣ oddLehmer A B m) : ¬ (q : ℤ) ∣ B := by
  intro hB
  let : Fact q.Prime := ⟨hq⟩
  have hBq : (B : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B q).mpr hB
  have hAq : (A : ZMod q) ≠ 0 := by
    intro hA
    have hD : q ∣ A.natAbs.gcd B.natAbs :=
      Nat.dvd_gcd ((abs_dvd_iff q A).mp ((ZMod.intCast_zmod_eq_zero_iff_dvd A q).mp hA))
        ((abs_dvd_iff q B).mp hB)
    rw [hAB.gcd_eq_one] at hD
    exact hq.not_dvd_one hD
  have hL := (ZMod.intCast_zmod_eq_zero_iff_dvd (oddLehmer A B m) q).mpr hd
  change (Int.castRingHom (ZMod q)) (oddLehmer A B m) = 0 at hL
  rw [oddLehmer_map, show (Int.castRingHom (ZMod q)) B = 0 from hBq,
      oddLehmer_at_B_zero] at hL
  exact (pow_ne_zero m hAq) hL

private theorem oddLehmer_not_dvd_two {A B : ℤ} (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ)
    (hm : ¬3 ∣ 2 * m + 1) : ¬ (2 : ℤ) ∣ oddLehmer A B m := by
  intro hd
  have hAB' : (A : ZMod 2) ≠ 0 ∨ (B : ZMod 2) ≠ 0 := by
    by_contra! hc
    have hD : 2 ∣ A.natAbs.gcd B.natAbs :=
      Nat.dvd_gcd ((abs_dvd_iff 2 A).mp ((ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp hc.1))
        ((abs_dvd_iff 2 B).mp ((ZMod.intCast_zmod_eq_zero_iff_dvd B 2).mp hc.2))
    rw [hAB.gcd_eq_one] at hD
    exact (by decide : ¬ 2 ∣ 1) hD
  have hL := (ZMod.intCast_zmod_eq_zero_iff_dvd (oddLehmer A B m) 2).mpr hd
  change (Int.castRingHom (ZMod 2)) (oddLehmer A B m) = 0 at hL
  rw [oddLehmer_map] at hL
  exact oddLehmer_two_ne_zero _ _ hAB' m hm hL

private theorem dvd_rational_num_iff {q : ℕ} (hq : q.Prime) {n d : ℤ}
    (hd : d ≠ 0) (hqd : ¬ (q : ℤ) ∣ d) :
    (q : ℤ) ∣ ((n : ℚ) / d).num ↔ (q : ℤ) ∣ n := by
  rw [← Rat.divInt_eq_div]
  obtain ⟨c, hnc, hdc⟩ := Rat.num_den_mk hd (rfl : Rat.divInt n d = _)
  constructor
  · exact fun h => dvd_trans h (Rat.num_dvd n hd)
  · intro h
    rw [hnc] at h
    exact ((integer_prime q hq).dvd_mul.mp h).resolve_left
      (fun hc => hqd (hdc ▸ dvd_mul_of_dvd_left hc _))

private theorem not_dvd_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ¬ (q : ℤ) ∣ 2 := by
  intro h
  have ht : q ∣ 2 := Int.ofNat_dvd.mp h
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp ht).elim hq.ne_one hq2

private theorem not_dvd_four {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ¬ (q : ℤ) ∣ 4 := by
  intro h
  have ht : (q : ℤ) ∣ (2 : ℤ) ^ 2 := by norm_num; exact h
  exact not_dvd_two hq hq2 ((integer_prime q hq).dvd_of_dvd_pow ht)


private theorem dvd_discriminant_of_equal_support {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {A B : ℤ} (hB : B ≠ 0) (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ)
    (hS : traceSupport ((A : ℚ) / B - 2) (2 * m + 1) =
      traceSupport ((A : ℚ) / B - 2) 1)
    (hL : (q : ℤ) ∣ oddLehmer A B m) : (q : ℤ) ∣ A - 4 * B := by
  have hqB := not_dvd_B_of_dvd_oddLehmer hq hAB m hL
  have hqD (j : ℕ) : ¬ (q : ℤ) ∣ 4 * B ^ j := by
    intro h
    exact ((integer_prime q hq).dvd_mul.mp h).elim (not_dvd_four hq hq2)
      (fun h => hqB ((integer_prime q hq).dvd_of_dvd_pow h))
  have hD (j : ℕ) : (4 : ℤ) * B ^ j ≠ 0 := by
    exact mul_ne_zero (by decide) (pow_ne_zero j hB)
  have hstep : q ∈ traceSupport ((A : ℚ) / B - 2) (2 * m + 1) := by
    change q.Prime ∧ q ∣ ((2 - tracePolynomial ((A : ℚ) / B - 2) (2 * m + 1)) / 4).num.natAbs
    rw [traceDiscriminant_odd_lehmer A B hB m]
    refine ⟨hq, (abs_dvd_iff _ _).mp ?_⟩
    apply (dvd_rational_num_iff hq (hD _) (hqD _)).mpr
    exact dvd_mul_of_dvd_right (dvd_pow hL (by decide : 2 ≠ 0)) _
  rw [hS] at hstep
  have hfirst := hstep.2
  change q ∣ ((2 - tracePolynomial ((A : ℚ) / B - 2) 1) / 4).num.natAbs at hfirst
  have heq : (2 - tracePolynomial ((A : ℚ) / B - 2) 1) / 4 =
      ((-(A - 4 * B) * oddLehmer A B 0 ^ 2 : ℤ) : ℚ) / ((4 * B ^ 1 : ℤ) : ℚ) := by
    exact traceDiscriminant_odd_lehmer A B hB 0
  rw [heq] at hfirst
  have h := (dvd_rational_num_iff hq (hD 1) (hqD 1)).mp ((abs_dvd_iff _ _).mpr hfirst)
  simpa only [oddLehmer, one_pow, mul_one, dvd_neg] using h

private theorem dvd_index_of_old_prime {q : ℕ} (hq : q.Prime)
    {A B : ℤ} (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ)
    (hL : (q : ℤ) ∣ oddLehmer A B m) (hM : (q : ℤ) ∣ A - 4 * B) :
    q ∣ 2 * m + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hA : (A : ZMod q) = 4 * (B : ZMod q) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 4 * B) q).mpr hM
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hB : (B : ZMod q) ≠ 0 := fun h =>
    not_dvd_B_of_dvd_oddLehmer hq hAB m hL ((ZMod.intCast_zmod_eq_zero_iff_dvd B q).mp h)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (oddLehmer A B m) q).mpr hL
  change (Int.castRingHom (ZMod q)) (oddLehmer A B m) = 0 at hz
  rw [oddLehmer_map] at hz
  change oddLehmer (A : ZMod q) (B : ZMod q) m = 0 at hz
  rw [hA, oddLehmer_at_zero_mem] at hz
  have hk := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero m hB)
  apply (ZMod.natCast_eq_zero_iff (2 * m + 1) q).mp
  push_cast
  exact hk

private theorem square_not_dvd_oddLehmer_of_old_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {A B : ℤ} (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) (hpm : p = 2 * m + 1)
    (hM : (p : ℤ) ∣ A - 4 * B) :
    ¬ (p : ℤ) ^ 2 ∣ oddLehmer A B m := by
  intro hL
  let P := (p ^ 2 : ℕ)
  have hpL : (p : ℤ) ∣ oddLehmer A B m := dvd_trans
    (by rw [pow_two]; exact dvd_mul_right _ _) hL
  have hpB := not_dvd_B_of_dvd_oddLehmer hp hAB m hpL
  have hP : (P : ℤ) = (p : ℤ) ^ 2 := by norm_num [P]
  have hp2 : ((p : ZMod P) : ZMod P) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hM' : ((A : ZMod P) - 4 * (B : ZMod P)) ^ 2 = 0 := by
    obtain ⟨t, ht⟩ := hM
    have he : (A : ZMod P) - 4 * (B : ZMod P) = (p : ZMod P) * (t : ZMod P) := by
      exact_mod_cast congrArg (fun r : ℤ => (r : ZMod P)) ht
    rw [he, mul_pow, hp2, zero_mul]
  have hz : oddLehmer (A : ZMod P) (B : ZMod P) m = 0 := by
    rw [← show (↑(oddLehmer A B m) : ZMod P) = oddLehmer (A : ZMod P) (B : ZMod P) m
      from oddLehmer_map (Int.castRingHom (ZMod P)) A B m]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hP ▸ hL)
  have ht := oddLehmer_at_square_zero (B : ZMod P) ((A : ZMod P) - 4 * (B : ZMod P)) hM' m
  rw [sub_add_cancel, hz, mul_zero] at ht
  have hpq : (2 * (m : ZMod P) + 1) = (p : ZMod P) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ZMod P)) hpm.symm
  have hpM : (p : ZMod P) * ((A : ZMod P) - 4 * (B : ZMod P)) = 0 := by
    obtain ⟨t, ht⟩ := hM
    have he : (A : ZMod P) - 4 * (B : ZMod P) = (p : ZMod P) * (t : ZMod P) := by
      exact_mod_cast congrArg (fun r : ℤ => (r : ZMod P)) ht
    rw [he, ← mul_assoc, ← pow_two, hp2, zero_mul]
  rw [hpq] at ht
  have hc : (p : ZMod P) * (6 * (B : ZMod P) ^ (m + 1)) = 0 := by
    linear_combination -ht - (m : ZMod P) * ((m : ZMod P) + 1) * (B : ZMod P) ^ m * hpM
  have hc' : ((P : ℤ) ∣ (p : ℤ) * (6 * B ^ (m + 1))) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hc
  rw [hP, pow_two] at hc'
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := (mul_dvd_mul_iff_left hpZ).mp hc'
  rcases (integer_prime p hp).dvd_mul.mp hd with h6 | hpow
  · have hnat := Int.ofNat_dvd.mp h6
    have hp6 := Nat.le_of_dvd (by decide : 0 < 6) hnat
    interval_cases p <;> contradiction
  · exact hpB ((integer_prime p hp).dvd_of_dvd_pow hpow)

theorem oddLehmer_natAbs_of_traceSupport_eq {A B : ℤ} (hB : B ≠ 0)
    (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) (hp : (2 * m + 1).Prime)
    (hp5 : 5 ≤ 2 * m + 1)
    (hS : traceSupport ((A : ℚ) / B - 2) (2 * m + 1) =
      traceSupport ((A : ℚ) / B - 2) 1) :
    (oddLehmer A B m).natAbs = 1 ∨ (oddLehmer A B m).natAbs = 2 * m + 1 := by
  let p := 2 * m + 1
  let a := (oddLehmer A B m).natAbs
  have hp3 : ¬3 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by decide) (by omega)
  have htwo : ¬2 ∣ a := fun h =>
    oddLehmer_not_dvd_two hAB m hp3 ((abs_dvd_iff _ _).mpr h)
  have only_prime (q : ℕ) (hq : q.Prime) (hqa : q ∣ a) : q = p := by
    have hq2 : q ≠ 2 := fun h => htwo (h ▸ hqa)
    have hqL := (abs_dvd_iff q _).mpr hqa
    have hqM := dvd_discriminant_of_equal_support hq hq2 hB hAB m hS hqL
    exact ((Nat.dvd_prime hp).mp (dvd_index_of_old_prime hq hAB m hqL hqM)).resolve_left
      hq.ne_one
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  right
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ha1
  have hpa : p ∣ a := (only_prime q hq hqa) ▸ hqa
  have hpL := (abs_dvd_iff p _).mpr hpa
  have hp2 : p ≠ 2 := by omega
  have hpM := dvd_discriminant_of_equal_support hp hp2 hB hAB m hS hpL
  have hsq : ¬p ^ 2 ∣ a := by
    intro h
    have hs := (abs_dvd_iff (p ^ 2) _).mpr h
    push_cast at hs
    exact square_not_dvd_oddLehmer_of_old_prime hp hp5 hAB m rfl hpM hs
  obtain ⟨k, hk⟩ := hpa
  have hk1 : k = 1 := by
    by_contra hk1
    obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
    have hra : r ∣ a := hk ▸ dvd_mul_of_dvd_right hrk p
    rw [only_prime r hr hra] at hrk
    apply hsq
    rw [pow_two, hk]
    exact (mul_dvd_mul_iff_left hp.ne_zero).mpr hrk
  simpa [hk1] using hk

end LSE
