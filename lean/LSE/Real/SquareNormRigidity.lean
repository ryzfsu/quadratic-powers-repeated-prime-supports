/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Real.PrimeGrowth
public import LSE.Real.SquareNormPrimeGrowth
public import LSE.Real.SquareNormCubic

@[expose] public section

set_option warningAsError true

namespace LSE


private theorem negativeSquare_double_formulas {u v p : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) :
    let J := u ^ 2 + 4 * v ^ 2
    (p ∈ negativeSquareSupport u v 1 ↔ p.Prime ∧ (if p = 2 then 8 ∣ J else p ∣ J)) ∧
      (p ∈ negativeSquareSupport u v 2 ↔
        p.Prime ∧ (if p = 2 then 8 ∣ J * u ^ 2 else p ∣ J * u ^ 2)) := by
  let J := u ^ 2 + 4 * v ^ 2
  have hB : (-(v ^ 2 : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (pow_pos hv 2).ne')
  have hJ : J.Coprime (v ^ 2) := by
    exact ((Nat.coprime_add_mul_right_right (v ^ 2) (u ^ 2) 4).mpr (hc.pow 2 2).symm).symm
  have h1 : invariantDiscriminant (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) 1 =
      (J : ℚ) / (4 * ((v ^ 2 : ℕ) : ℚ)) := by
    rw [invariantDiscriminant_one _ _ hB]
    push_cast [J]
    ring
  have h2 : invariantDiscriminant (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) 2 =
      -((J * u ^ 2 : ℕ) : ℚ) / (4 * (((v ^ 2) ^ 2 : ℕ) : ℚ)) := by
    rw [invariantDiscriminant_two _ _ hB]
    push_cast [J]
    ring
  simp only [negativeSquareSupport_eq_invariant hu hv, invariantSupport, Set.mem_ofPred_eq, h1, h2]
  have hn (r : ℚ) : primeSupport r p ↔ primeSupport (-r) p := by
    simp [primeSupport, Int.natAbs_neg]
  constructor
  · rw [hn, ← neg_div]
    exact primeSupport_quarter_fraction (pow_pos hv 2) hJ
  · exact primeSupport_quarter_fraction (pow_pos (pow_pos hv 2) 2)
      ((hJ.mul_left (hc.pow 2 2)).pow_right 2)

theorem negativeSquareSupport_one_eq_double_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) :
    negativeSquareSupport u v 1 = negativeSquareSupport u v 2 ↔ u = 1 ∨ u = 2 := by
  let J := u ^ 2 + 4 * v ^ 2
  constructor
  · intro h
    have hprime (p : ℕ) (hp : p.Prime) (hpu : p ∣ u) : p = 2 := by
      by_contra hp2
      obtain ⟨f1, f2⟩ := negativeSquare_double_formulas (p := p) hu hv hc
      have hpu2 : p ∣ u ^ 2 := dvd_pow hpu (by decide)
      have hmem := f2.mpr ⟨hp, by simpa only [ite_eq_right hp2] using dvd_mul_of_dvd_right hpu2 J⟩
      have hpJ : p ∣ J := by simpa only [ite_eq_right hp2] using (f1.mp (h ▸ hmem)).2
      have hp4v : p ∣ 4 * v ^ 2 := by simpa [J] using Nat.dvd_sub hpJ hpu2
      rcases hp.dvd_mul.mp hp4v with hp4 | hpv
      · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4))).resolve_left hp.ne_one)
      · exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpu (hp.dvd_of_dvd_pow hpv))
    let e := u.primeFactorsList.length
    have he : u = 2 ^ e := Nat.eq_prime_pow_of_unique_prime_dvd hu.ne' (fun {p} => hprime p)
    have hesmall : e < 2 := by
      by_contra! he2
      have h4u : 4 ∣ u := he ▸ Nat.pow_dvd_pow 2 he2
      have h2u := dvd_trans (by decide : 2 ∣ 4) h4u
      have hvodd : ¬ 2 ∣ v := fun h2v => Nat.prime_two.not_dvd_one
        (hc.gcd_eq_one ▸ Nat.dvd_gcd h2u h2v)
      have h8u : 8 ∣ u ^ 2 := by
        have h16u : 16 ∣ u ^ 2 := pow_dvd_pow_of_dvd h4u 2
        exact dvd_trans (by decide : 8 ∣ 16) h16u
      obtain ⟨f1, f2⟩ := negativeSquare_double_formulas (p := 2) hu hv hc
      have hm2 := f2.mpr ⟨Nat.prime_two, by simpa using dvd_mul_of_dvd_right h8u J⟩
      have h8J : 8 ∣ J := (f1.mp (h ▸ hm2)).2
      have h8v : 8 ∣ 4 * v ^ 2 := by simpa [J] using Nat.dvd_sub h8J h8u
      exact hvodd (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h8v))
    interval_cases e <;> simp_all
  · rintro (rfl | rfl)
    · ext p
      obtain ⟨h1, h2⟩ := negativeSquare_double_formulas (p := p) hu hv hc
      rw [h1, h2]
      norm_num
    · have hvodd : ¬ 2 ∣ v := Nat.prime_two.dvd_iff_not_coprime.not.mpr (not_not.mpr hc)
      have hvmod : v % 2 = 1 := by omega
      let J := 2 ^ 2 + 4 * v ^ 2
      have h8J : 8 ∣ J := by
        have htwo : 2 ∣ 1 + v ^ 2 := by
          apply Nat.dvd_iff_mod_eq_zero.mpr
          rw [Nat.add_mod, Nat.pow_mod v 2 2, hvmod]
        have h := Nat.mul_dvd_mul_left 4 htwo
        convert h using 1
        dsimp [J]
        ring
      ext p
      obtain ⟨h1, h2⟩ := negativeSquare_double_formulas (p := p) hu hv hc
      rw [h1, h2]
      refine and_congr_right fun hp => ?_
      by_cases hp2 : p = 2
      · subst p
        exact ⟨fun _ => dvd_mul_of_dvd_left h8J _, fun _ => h8J⟩
      · simp only [ite_eq_right hp2]
        exact ⟨fun h => dvd_mul_of_dvd_left h _, fun h => (hp.dvd_mul.mp h).resolve_right
          (fun h4 => hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h4)).resolve_left hp.ne_one))⟩

/-- Every collision, at any positive indices, for a negative square norm. -/
theorem negativeSquare_collisions {u v i j : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) (hi : 0 < i) (hij : i < j) :
    negativeSquareSupport u v i = negativeSquareSupport u v j ↔
      (i = 1 ∧ j = 2 ∧ (u = 1 ∨ u = 2)) ∨
        (u = 1 ∧ v = 1 ∧ i ∈ ({1, 2, 3, 5} : Finset ℕ) ∧
          j ∈ ({1, 2, 3, 5} : Finset ℕ)) := by
  let x : ℚ := -((u : ℚ) ^ 2) / (v : ℚ) ^ 2 - 2
  have hS (k : ℕ) : traceSupport x k = negativeSquareSupport u v k :=
    traceSupport_negativeSquare hu hv k
  have hGcd (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) :
      negativeSquareSupport u v (a.gcd b) =
        negativeSquareSupport u v a ∩ negativeSquareSupport u v b := by
    simpa only [hS] using traceSupport_gcd x a b
  have hReindex (g k : ℕ) :
      traceSupport (tracePolynomial x g) k = negativeSquareSupport u v (g * k) :=
    (traceSupport_mul x g k).trans (hS _)
  apply negativeSquare_collisions_of_prime_steps hu hv hc hi hij hGcd
  · intro g p hg he hp
    let a := negativeTraceNumerator u v g
    let b := v ^ g
    have hb : 0 < b := pow_pos hv g
    have hgt : 2 * b < a := negativeTraceNumerator_even_gt hu hv hg he
    have hquotient : tracePolynomial x g = (a : ℚ) ^ 2 / (b : ℚ) ^ 2 - 2 := by
      rw [tracePolynomial_negativeSquare hv, show (-1 : ℚ) ^ g = 1 from he.neg_one_pow, one_mul,
        div_pow]
      simp [a, b]
    have hpow (k : ℕ) : invariantSupport (a ^ 2 : ℕ) (b ^ 2 : ℕ) k =
        negativeSquareSupport u v (g * k) := by
      rw [invariantSupport_eq_traceSupport, ← hReindex, hquotient]
      push_cast
      rfl
    have hn := positiveReal_square_support_ne_prime_step (j := 1) hb hgt (by decide) hp
    simpa only [hpow, mul_one, one_mul] using hn
  · intro g p ho hp
    let a := negativeTraceNumerator u v g
    let b := v ^ g
    have hg : 0 < g := by obtain ⟨n, h⟩ := ho; omega
    have ha : 0 < a := negativeTraceNumerator_pos hu hv g
    have hb : 0 < b := pow_pos hv g
    have hab : a.Coprime b := negativeTraceNumerator_coprime hc hg
    have hquotient : tracePolynomial x g = -((a : ℚ) ^ 2) / (b : ℚ) ^ 2 - 2 := by
      rw [tracePolynomial_negativeSquare hv, show (-1 : ℚ) ^ g = -1 from ho.neg_one_pow,
        neg_one_mul, div_pow, neg_div]
      simp [a, b]
    have hpow (k : ℕ) : negativeSquareSupport a b k = negativeSquareSupport u v (g * k) := by
      rw [← traceSupport_negativeSquare ha hb, ← hquotient, hReindex]
    have h1 : negativeSquareSupport a b 1 = negativeSquareSupport u v g := by
      simpa only [mul_one] using hpow 1
    rw [← h1, ← hpow, negativeSquarePrimeCriterion_iff ha hb hab hp]
    by_cases hp5 : 5 ≤ p
    · rw [← traceSupport_negativeSquare ha hb, ← traceSupport_negativeSquare ha hb, eq_comm,
        negativeSquare_traceSupport_eq_largePrime_iff ha hb hab hp hp5]
      have h2 : p ≠ 2 := by omega
      have h3 : p ≠ 3 := by omega
      simp [h2, h3]
    · have hp23 : p = 2 ∨ p = 3 := by
        have hp2 := hp.two_le
        interval_cases p <;> norm_num at hp <;> decide
      rcases hp23 with rfl | rfl
      · simpa using negativeSquareSupport_one_eq_double_iff ha hb hab
      · simpa using (negativeSquareSupport_odd_eq_triple_iff (g := 1) ha hb hab (by decide))

end LSE
