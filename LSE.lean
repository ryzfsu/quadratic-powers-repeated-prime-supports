/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.RootPairs
public import LSE.Real.Classification
public import LSE.Real.TripleFiberFamily
public import LSE.Circle.SquareClass
public import LSE.Power.Classification

@[expose] public section

/-! # Repeated prime supports of quadratic powers

Theorem 1.1. The definitions and fiber tests are in `LSE.Statement`.
-/

namespace LSE


/-- For every quadratic power pair of infinite quotient order, its normalized physical
discriminants and powered trace invariants satisfy the classification of Theorem 1.1. -/
theorem repeated_prime_supports {R : Type*} [CommRing R] [IsReduced R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (ht : a+b=algebraMap ℚ R t) (hn : a*b=algebraMap ℚ R e)
    (he : e≠0) (hquotient : ∀ j : ℕ, 0 < j → rootQuotient e a ^ j ≠ 1) :
    (∀ j : ℕ, algebraMap ℚ R (orbitDiscriminant t e j) =
      1 - (a^j+b^j)^2 * algebraMap ℚ R ((4*e^j)⁻¹)) ∧
    (∀ h : ℕ, algebraMap ℚ R (powerInvariant t e h) =
      (a^h+b^h)^2 * algebraMap ℚ R ((e^h)⁻¹)) ∧ Classification t e := by
  have ha : quotientAperiodic t e := by
    intro j hj H
    exact hquotient j hj (rootQuotient_pow_eq_one_of_tracePolynomial_eq_two t e a b ht hn he j H)
  refine ⟨traceDiscriminant_of_pair _ _ _ _ ht hn he, powerInvariant_pair _ _ _ _ ht hn he,
    square_invariant_iff_square_norm (signedUnit_trace_bounds ha).1 he,
    ⟨tripleFiberFamily_injective,fun k j hj => tripleFiberFamily_fiber k j hj⟩,
    fun hd _ _ hi hj => real_orbit_eq_iff ha he hd hi hj,
    fun hd _ hy hs => circular_coordinates ha hd hy hs, ?_,
    fun hd _ hy hs _ _ hi hj => circular_orbit_eq_iff ha hd hy hs hi hj,
    fun _ _ hy hs S => circular_orbit_multiplicity ha hy hs S,
    fun hs _ hj => circular_orbit_exception_iff hs hj,
    fun hd _ hh => circular_orbit_primitive ha hd hh,
    fun hd _ _ hh hp hp5 => circular_orbit_even_prime_step_iff ha hd hh hp hp5,
    fun hd _ _ _ hh hq hp hp5 hc hb => circular_orbit_coprime_step_ne ha hd hh hq hp hp5 hc hb,
    fun hd _ _ _ hh hq2 hq13 hp hp17 => circular_orbit_small_source_ne ha hd hh hq2 hq13 hp hp17,
    fun hd _ _ hh hp hp11 => circular_orbit_cube_step_ne ha hd hh hp hp11⟩
  intro hd y hy hshape g k hg hk
  have hc := circular_coordinates ha hd hy hshape
  change traceSupport (t^2/e-2) (g*k) = traceSupport (t^2/e-2) g ↔ _
  rw [hshape]
  exact Circle.circle_relative_mobius hy hc.1 hc.2 hg hk

end LSE
