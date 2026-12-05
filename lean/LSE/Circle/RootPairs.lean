/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.Indices

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

theorem powerInvariant_pair {R : Type*} [CommRing R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (ht : a+b=algebraMap ℚ R t) (hn : a*b=algebraMap ℚ R e)
    (he : e≠0) (h : ℕ) : algebraMap ℚ R (powerInvariant t e h) =
        (a^h+b^h)^2 * algebraMap ℚ R ((e^h)⁻¹) := by
  let f := algebraMap ℚ R
  have hh := traceDiscriminant_of_pair t e a b ht hn he h
  have h4 : (4:R) * f ((4:ℚ)⁻¹) = 1 := by
    rw [←show f (4:ℚ)=4 from map_ofNat f 4, ←map_mul]
    norm_num
  rw [powerInvariant, show tracePolynomial (t^2/e-2) h + 2 =
    4 - 4 * ((2 - tracePolynomial (t^2/e-2) h)/4) by ring,
    map_sub, map_mul, map_ofNat, hh, mul_inv, map_mul]
  change 4-4*(1-(a^h+b^h)^2*(f ((4:ℚ)⁻¹)*f ((e^h)⁻¹))) = _
  linear_combination (a^h+b^h)^2*f ((e^h)⁻¹)*h4

theorem circular_coordinates {t e y : ℚ} (ha : quotientAperiodic t e)
    (hdisc : t^2 < 4*e) (hy : 0 < y) (hshape : t^2/e=y^2) :
    y < 2 ∧ y ≠ 1 := by
  have he : 0 < e := by nlinarith [sq_nonneg t]
  have hw : t^2/e < 4 := (div_lt_iff₀ he).mpr hdisc
  rw [hshape] at hw
  refine ⟨by nlinarith, ?_⟩
  rintro rfl
  have H := ha 3 (by decide)
  rw [hshape] at H
  norm_num [tracePolynomial] at H

theorem circular_orbit_eq_iff {t e y : ℚ} (ha : quotientAperiodic t e)
    (hdisc : t^2 < 4*e) (hy : 0 < y) (hshape : t^2/e=y^2)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    orbitSupport t e i = orbitSupport t e j ↔
      let d := i.gcd j
      circularRelativeTest y d (i/d) ∧ circularRelativeTest y d (j/d) := by
  have hc := circular_coordinates ha hdisc hy hshape
  change traceSupport (t^2/e-2) i = traceSupport (t^2/e-2) j ↔ _
  rw [hshape]
  exact circular_support_eq_iff hy hc.1 hc.2 hi hj

theorem circular_orbit_multiplicity {t e y : ℚ} (ha : quotientAperiodic t e)
    (hy : 0 < y) (hshape : t^2/e=y^2) (S : Set ℕ) :
    let F := {j : ℕ | 0 < j ∧ orbitSupport t e j = S}
    F.encard ≤ 2 ∨ (F = (↑exceptionalIndices : Set ℕ) ∧ y=1/2 ∧ S=({3,5}:Set ℕ)) := by
  have hyap : quotientAperiodic y 1 := by
    intro n hn
    simpa [hshape] using ha n hn
  have hS (n : ℕ) : orbitSupport y 1 n = orbitSupport t e n := by
    change traceSupport (y^2/1-2) n=traceSupport (t^2/e-2) n
    rw [hshape,div_one]
  simpa only [hS, abs_of_pos hy, true_and, false_and, or_false,
    show ¬(1:ℚ) = -1 by norm_num] using
    (orbitSupport_multiplicity hyap (Or.inl rfl) S)

theorem circular_orbit_exception_iff {t e : ℚ} (hs : t^2/e=(1/2:ℚ)^2)
    {j : ℕ} (hj : 0 < j) : orbitSupport t e j = ({3,5}:Set ℕ) ↔ j∈exceptionalIndices := by
  have h : orbitSupport t e j = orbitSupport (1/2) 1 j := by
    change traceSupport (t^2/e-2) j = traceSupport _ j
    rw [hs,div_one]
  rw [h]
  exact orbitSupport_circular_exception_iff (by norm_num) hj

theorem circular_orbit_even_prime_step_iff {t e : ℚ} (ha : quotientAperiodic t e)
    (hdisc : t^2 < 4*e) {h p : ℕ} (hh : 0 < h) (hp : p.Prime) (hp5 : 5≤p) :
    orbitSupport t e ((2*h)*p) = orbitSupport t e (2*h) ↔
      p=5 ∧ h=1 ∧ (t^2/e=3/2 ∨ t^2/e=5/2) := by
  have he : 0 < e := by nlinarith [sq_nonneg t]
  have ht := (signedUnit_trace_bounds ha).1
  have hl : 0 < t^2/e := div_pos (sq_pos_of_ne_zero ht) he
  have hu : t^2/e<4 := (div_lt_iff₀ he).mpr hdisc
  have hx : |t^2/e-2|<2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  change traceSupport (t^2/e-2) ((2*h)*p) = traceSupport (t^2/e-2) (2*h) ↔ _
  simpa only [sub_add_cancel] using circular_even_prime_step_iff hx ha hh hp hp5

end LSE
