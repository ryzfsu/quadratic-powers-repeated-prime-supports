/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddRank

@[expose] public section

set_option warningAsError true

namespace LSE

private theorem scalar_inverse_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (e : ℚ) (he : e ≠ 0) :
    algebraMap ℚ R e * algebraMap ℚ R e⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ he, map_one]

theorem rootQuotient_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (e : ℚ) (a b : R) (hnorm : a * b = algebraMap ℚ R e) (he : e ≠ 0) :
    rootQuotient e a * rootQuotient e b = 1 := by
  unfold rootQuotient
  calc
    _ = ((a * b) * algebraMap ℚ R e⁻¹) ^ 2 := by ring
    _ = 1 := by rw [hnorm, scalar_inverse_mul e he, one_pow]

theorem rootQuotient_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (htrace : a + b = algebraMap ℚ R t)
    (hnorm : a * b = algebraMap ℚ R e) (he : e ≠ 0) :
    rootQuotient e a + rootQuotient e b = algebraMap ℚ R (t ^ 2 / e - 2) := by
  unfold rootQuotient
  rw [div_eq_mul_inv, map_sub, map_mul, map_pow, map_ofNat, ← htrace]
  have h : (a * b) * algebraMap ℚ R e⁻¹ = 1 := by
    rw [hnorm, scalar_inverse_mul e he]
  linear_combination -2 * h

theorem tracePolynomial_rootQuotient {R : Type*} [CommRing R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (htrace : a + b = algebraMap ℚ R t)
    (hnorm : a * b = algebraMap ℚ R e) (he : e ≠ 0) (j : ℕ) :
    algebraMap ℚ R (tracePolynomial (t ^ 2 / e - 2) j) =
      rootQuotient e a ^ j + rootQuotient e b ^ j := by
  rw [tracePolynomial_map, ← rootQuotient_sum t e a b htrace hnorm he]
  exact tracePolynomial_roots _ _ (rootQuotient_mul e a b hnorm he) j

/-- The rational discriminant agrees with the power-pair formula in any commutative
rational algebra. The scalar inverse also makes sense in the split algebra. -/
theorem traceDiscriminant_of_pair {R : Type*} [CommRing R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (htrace : a + b = algebraMap ℚ R t)
    (hnorm : a * b = algebraMap ℚ R e) (he : e ≠ 0) (j : ℕ) :
    algebraMap ℚ R ((2 - tracePolynomial (t ^ 2 / e - 2) j) / 4) =
      1 - (a ^ j + b ^ j) ^ 2 * algebraMap ℚ R ((4 * e ^ j)⁻¹) := by
  have hprod : a ^ j * b ^ j * (algebraMap ℚ R e⁻¹) ^ j = 1 := by
    rw [← mul_pow, ← mul_pow, hnorm, scalar_inverse_mul e he, one_pow]
  have hquarter :
      (4 : R) * algebraMap ℚ R (4⁻¹ : ℚ) = 1 := by
    simpa only [map_ofNat] using scalar_inverse_mul (R := R) 4 (by norm_num)
  have h3 := tracePolynomial_rootQuotient t e a b htrace hnorm he j
  have mul_exp (c : R) : (c ^ 2) ^ j = (c ^ j) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [div_eq_mul_inv, map_mul, map_sub, map_ofNat, h3, mul_inv, ← inv_pow, map_mul,
    map_pow, rootQuotient, rootQuotient, mul_pow, mul_pow, mul_exp, mul_exp]
  linear_combination 2 * algebraMap ℚ R (4⁻¹ : ℚ) * hprod + hquarter

theorem rootQuotient_pow_eq_one_of_tracePolynomial_eq_two {R : Type*} [CommRing R]
    [IsReduced R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (htrace : a + b = algebraMap ℚ R t)
    (hnorm : a * b = algebraMap ℚ R e) (he : e ≠ 0) (j : ℕ)
    (h : tracePolynomial (t ^ 2 / e - 2) j = 2) :
    rootQuotient e a ^ j = 1 := by
  have hprod := congrArg (fun r : R => r ^ j) (rootQuotient_mul e a b hnorm he)
  rw [mul_pow, one_pow] at hprod
  have hsum := tracePolynomial_rootQuotient t e a b htrace hnorm he j
  rw [h, map_ofNat] at hsum
  have hsq : (rootQuotient e a ^ j - 1) ^ 2 = 0 := by
    linear_combination -(rootQuotient e a ^ j) * hsum - hprod
  exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨2, hsq⟩)

end LSE
