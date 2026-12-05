/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddLehmer
public import LSE.Arithmetic.GreatestCommonDivisor

@[expose] public section

set_option warningAsError true

namespace LSE

private theorem step_oddLehmer_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : R) (m : ℕ) :
    f (oddLehmer A B m) = oddLehmer (f A) (f B) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp [oddLehmer]
  | more m h₀ h₁ => simp [oddLehmer, h₀, h₁, map_ofNat]

private theorem step_oddLehmer_zero_right {R : Type*} [CommRing R] (A : R) (m : ℕ) :
    oddLehmer A 0 m = A ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp [oddLehmer]
  | more m h₀ h₁ => simp [oddLehmer, h₀, h₁, pow_succ, mul_comm]

private theorem step_oddLehmer_scale {F : Type*} [Field F] (A B : F) (hB : B ≠ 0) (m : ℕ) :
    oddLehmer A B m = B ^ m * oddLehmer (A / B) 1 m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one =>
      simp only [oddLehmer, pow_one]
      field_simp
  | more m h₀ h₁ =>
      rw [oddLehmer, oddLehmer, h₀, h₁]
      simp only [one_pow, pow_succ]
      field_simp

private theorem tracePolynomial_prime_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    tracePolynomial x p = x := by
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  let s := f x
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : (2 : ZMod p) = 0 := f.injective (by rw [map_ofNat, map_zero]; exact h)
    have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h')
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hpd).resolve_left (Fact.out : p.Prime).ne_one)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4) (by decide : 0 < 2)
  let a := (s + y) / 2
  let b := (s - y) / 2
  have hsum : a + b = s := by
    change (s + y) / 2 + (s - y) / 2 = s
    rw [← add_div, div_eq_iff h2]
    ring
  have hprod : a * b = 1 := by
    change ((s + y) / 2) * ((s - y) / 2) = 1
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination -hy
  apply f.injective
  rw [tracePolynomial_map]
  change tracePolynomial s p = s
  rw [← hsum, tracePolynomial_roots _ _ hprod, ← add_pow_char, hsum]
  change f x ^ p = f x
  rw [← map_pow, ZMod.pow_card]

private theorem prime_not_dvd_int_den_of_coprime {q : ℕ} (hq : q.Prime) {A B : ℤ}
    (hAB : A.natAbs.Coprime B.natAbs) (hA : (q : ℤ) ∣ A) : ¬ (q : ℤ) ∣ B := by
  intro hB
  have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hA) (Int.natCast_dvd.mp hB)
  exact hq.not_dvd_one (hAB.gcd_eq_one ▸ hg)

/-- At a prime odd index, the index prime can divide the Lehmer factor
only if it already divides the original discriminant. -/
theorem indexPrime_dvd_discriminant_of_dvd_oddLehmer {A B : ℤ}
    (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) (hp : (2 * m + 1).Prime)
    (hL : ((2 * m + 1 : ℕ) : ℤ) ∣ oddLehmer A B m) :
    ((2 * m + 1 : ℕ) : ℤ) ∣ A - 4 * B := by
  let p := 2 * m + 1
  let : Fact p.Prime := ⟨hp⟩
  let a := (A : ZMod p)
  let b := (B : ZMod p)
  have hp2 : p ≠ 2 := by dsimp [p]; omega
  have hz : oddLehmer a b m = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (oddLehmer A B m) p).mpr hL
    change (Int.castRingHom (ZMod p)) (oddLehmer A B m) = 0 at h
    rw [step_oddLehmer_map] at h
    exact h
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := by
      intro ha
      exact prime_not_dvd_int_den_of_coprime hp hAB
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb)
    rw [hb, step_oddLehmer_zero_right] at hz
    exact pow_ne_zero m ha hz
  rw [step_oddLehmer_scale _ _ hb] at hz
  have hunit : oddLehmer (a / b) 1 m = 0 :=
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)
  have ht := tracePolynomial_odd_factor (a / b - 2) m
  rw [sub_add_cancel, hunit, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    tracePolynomial_prime_zmod hp2] at ht
  have hquot : a / b = 4 := by linear_combination ht
  have hm : a - 4 * b = 0 := sub_eq_zero.mpr ((div_eq_iff hb).mp hquot)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 4 * B) p).mp
  push_cast
  exact hm

private theorem prime_step_mem_two_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (x : ℚ) :
    2 ∈ traceSupport x p ↔ 2 ∈ traceSupport x 1 := by
  have hp24 : ¬ p ∣ 24 := by
    intro h
    have h' : p ∣ 2 ^ 3 * 3 := h
    rcases hp.dvd_mul.mp h' with h₂ | h₃
    · have h₂' := hp.dvd_of_dvd_pow h₂
      exact (by omega : p ≠ 2) (((Nat.dvd_prime Nat.prime_two).mp h₂').resolve_left hp.ne_one)
    · exact (by omega : p ≠ 3) (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h₃).resolve_left hp.ne_one)
  by_cases hd : 2 ∣ x.den
  · simp [traceSupport_denominator_excluded x 2 p Nat.prime_two hd hp.pos,
      traceSupport_denominator_excluded x 2 1 Nat.prime_two hd (by decide)]
  · rw [traceSupport_two_iff x p hd, traceSupport_two_iff x 1 hd]
    let r := dyadicResidueRank (dyadicTraceResidue x hd)
    have hr : r ∣ 24 := (by decide : ∀ t : ZMod 8, dyadicResidueRank t ∣ 24) _
    exact ⟨fun h => ((Nat.dvd_prime hp).mp h).elim (fun h₁ => by rw [h₁])
      (fun h₁ => (hp24 (h₁ ▸ hr)).elim), fun h => dvd_trans h (one_dvd _)⟩

private theorem step_dvd_rational_num_iff {q : ℕ} (hq : q.Prime) {n d : ℤ}
    (hd : d ≠ 0) (hqd : ¬ (q : ℤ) ∣ d) :
    (q : ℤ) ∣ ((n : ℚ) / d).num ↔ (q : ℤ) ∣ n := by
  rw [← Rat.divInt_eq_div]
  obtain ⟨c, hnc, hdc⟩ := Rat.num_den_mk hd (rfl : Rat.divInt n d = _)
  constructor
  · exact fun h => dvd_trans h (Rat.num_dvd n hd)
  · intro h
    rw [hnc] at h
    exact ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp h).resolve_left
      (fun hc => hqd (hdc ▸ dvd_mul_of_dvd_left hc _))

private theorem step_not_dvd_B_of_dvd_oddLehmer {q : ℕ} (hq : q.Prime)
    {A B : ℤ} (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ)
    (hd : (q : ℤ) ∣ oddLehmer A B m) : ¬ (q : ℤ) ∣ B := by
  intro hB
  let : Fact q.Prime := ⟨hq⟩
  have hBq : (B : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B q).mpr hB
  have hAq : (A : ZMod q) ≠ 0 := by
    intro hz
    exact prime_not_dvd_int_den_of_coprime hq hAB
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A q).mp hz) hB
  have hL := (ZMod.intCast_zmod_eq_zero_iff_dvd (oddLehmer A B m) q).mpr hd
  change (Int.castRingHom (ZMod q)) (oddLehmer A B m) = 0 at hL
  rw [step_oddLehmer_map, show (Int.castRingHom (ZMod q)) B = 0 from hBq,
      step_oddLehmer_zero_right] at hL
  exact (pow_ne_zero m hAq) hL

private theorem oddPrime_mem_traceSupport_odd_iff {A B : ℤ} (hB : B ≠ 0)
    (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q ∈ traceSupport ((A : ℚ) / B - 2) (2 * m + 1) ↔
      (q : ℤ) ∣ A - 4 * B ∨ (q : ℤ) ∣ oddLehmer A B m := by
  let M := A - 4 * B
  let L := oddLehmer A B m
  let D := 4 * B ^ (2 * m + 1)
  have hqI := Nat.prime_iff_prime_int.mp hq
  have hD : D ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hB)
  have hn : q ∈ traceSupport ((A : ℚ) / B - 2) (2 * m + 1) ↔
      (q : ℤ) ∣ (((-M * L ^ 2 : ℤ) : ℚ) / (D : ℚ)).num := by
    change (q.Prime ∧ q ∣ ((2 - tracePolynomial ((A : ℚ) / B - 2) (2 * m + 1)) / 4).num.natAbs) ↔ _
    rw [traceDiscriminant_odd_lehmer A B hB, and_iff_right hq, Int.natCast_dvd]
  rw [hn]
  constructor
  · intro h
    rw [← Rat.divInt_eq_div] at h
    rcases hqI.dvd_mul.mp (dvd_trans h (Rat.num_dvd _ hD)) with hM | hL
    · exact Or.inl (dvd_neg.mp hM)
    · exact Or.inr (hqI.dvd_of_dvd_pow hL)
  · intro h
    have hqB : ¬ (q : ℤ) ∣ B := by
      rcases h with hM | hL
      · intro hqB
        have hqA : (q : ℤ) ∣ A := by
          simpa using dvd_add hM (dvd_mul_of_dvd_right hqB 4)
        exact prime_not_dvd_int_den_of_coprime hq hAB hqA hqB
      · exact step_not_dvd_B_of_dvd_oddLehmer hq hAB m hL
    have hq4 : ¬ (q : ℤ) ∣ 4 := by
      intro h
      have hd := hqI.dvd_of_dvd_pow (show (q : ℤ) ∣ 2 ^ 2 from h)
      exact hq2 (((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd)).resolve_left hq.ne_one)
    have hqD : ¬ (q : ℤ) ∣ D := fun hh =>
      (hqI.dvd_mul.mp hh).elim hq4 (fun hh => hqB (hqI.dvd_of_dvd_pow hh))
    apply (step_dvd_rational_num_iff hq hD hqD).mpr
    rcases h with hM | hL
    · exact dvd_mul_of_dvd_left (dvd_neg.mpr hM) _
    · exact dvd_mul_of_dvd_right (dvd_pow hL (by decide : 2 ≠ 0)) _

/-- The primes entering the reduced discriminant support at an odd prime index. -/
theorem prime_not_mem_traceSupport_one_iff {A B : ℤ} (hB : B ≠ 0)
    (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) (hp : (2 * m + 1).Prime)
    (hp5 : 5 ≤ 2 * m + 1) (q : ℕ) :
    q ∈ traceSupport ((A : ℚ) / B - 2) (2 * m + 1) \
        traceSupport ((A : ℚ) / B - 2) 1 ↔
      q.Prime ∧ q ≠ 2 ∧ (q : ℤ) ∣ oddLehmer A B m ∧ ¬ (q : ℤ) ∣ A - 4 * B := by
  let x := (A : ℚ) / B - 2
  have hbase (hq : q.Prime) (hq2 : q ≠ 2) : q ∈ traceSupport x 1 ↔ (q : ℤ) ∣ A - 4 * B := by
    have h := oddPrime_mem_traceSupport_odd_iff hB hAB 0 hq hq2
    have hnd : ¬ (q : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hq).not_dvd_one
    simpa [x, oddLehmer, hnd] using h
  constructor
  · rintro ⟨hstep, hn⟩
    have hq : q.Prime := hstep.1
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      exact hn ((prime_step_mem_two_iff hp hp5 x).mp hstep)
    have hM : ¬ (q : ℤ) ∣ A - 4 * B := fun h => hn ((hbase hq hq2).mpr h)
    exact ⟨hq, hq2, ((oddPrime_mem_traceSupport_odd_iff hB hAB m hq hq2).mp hstep).resolve_left hM, hM⟩
  · rintro ⟨hq, hq2, hL, hM⟩
    exact ⟨(oddPrime_mem_traceSupport_odd_iff hB hAB m hq hq2).mpr (Or.inr hL),
      fun h => hM ((hbase hq hq2).mp h)⟩

/-- The small Lehmer factor criterion suffices at every prime index at least five,
for primitive signed coordinates and the reduced rational discriminant support. -/
theorem traceSupport_eq_of_oddLehmer_natAbs {A B : ℤ} (hB : B ≠ 0)
    (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) (hp : (2 * m + 1).Prime)
    (hp5 : 5 ≤ 2 * m + 1)
    (hL : (oddLehmer A B m).natAbs = 1 ∨ (oddLehmer A B m).natAbs = 2 * m + 1) :
    traceSupport ((A : ℚ) / B - 2) (2 * m + 1) = traceSupport ((A : ℚ) / B - 2) 1 := by
  let x := (A : ℚ) / B - 2
  apply Set.Subset.antisymm _ (traceSupport_mono x (one_dvd _))
  intro q hq
  by_contra hn
  obtain ⟨hqp, _, hqL, hqM⟩ := (prime_not_mem_traceSupport_one_iff hB hAB m hp hp5 q).mp ⟨hq, hn⟩
  have habs := Int.natCast_dvd.mp hqL
  rcases hL with h₁ | hpL
  · exact hqp.not_dvd_one (h₁ ▸ habs)
  · have hqp' : q = 2 * m + 1 := ((Nat.dvd_prime hp).mp (hpL ▸ habs)).resolve_left hqp.ne_one
    subst q
    exact hqM (indexPrime_dvd_discriminant_of_dvd_oddLehmer hAB m hp hqL)

/-- Exact reduced-support criterion at a prime odd Lehmer index at least five. -/
theorem traceSupport_eq_iff_oddLehmer_natAbs {A B : ℤ} (hB : B ≠ 0)
    (hAB : A.natAbs.Coprime B.natAbs) (m : ℕ) (hp : (2 * m + 1).Prime)
    (hp5 : 5 ≤ 2 * m + 1) :
    traceSupport ((A : ℚ) / B - 2) (2 * m + 1) = traceSupport ((A : ℚ) / B - 2) 1 ↔
      (oddLehmer A B m).natAbs = 1 ∨ (oddLehmer A B m).natAbs = 2 * m + 1 :=
  ⟨oddLehmer_natAbs_of_traceSupport_eq hB hAB m hp hp5,
    traceSupport_eq_of_oddLehmer_natAbs hB hAB m hp hp5⟩

end LSE
