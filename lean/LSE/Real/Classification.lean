/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Real.PositiveOrbits
public import LSE.Real.NegativeClassification

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

/-- For every real quadratic or split shape, all collisions lie in the first fiber. -/
theorem real_orbit_eq_iff {t e : ℚ} (ha : quotientAperiodic t e) (he : e ≠ 0)
    (hd : 4*e<t^2) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let w := t^2/e
    let R := realFirstFiber (shapeNumerator w) (shapeDenominator w)
    orbitSupport t e i = orbitSupport t e j ↔ i=j ∨ (i∈R ∧ j∈R) := by
  rcases lt_or_gt_of_ne he with hneg|hpos
  · let w := t^2/e
    let A := shapeNumerator w
    let v := w.den
    have hw : w < 0 := div_neg_of_pos_of_neg (sq_pos_of_ne_zero (signedUnit_trace_bounds ha).1) hneg
    have hB : shapeDenominator w= -(v:ℤ) := by simp [shapeDenominator,hw,v]
    have hv : 0 < v := w.den_pos
    have hA : 0 < A := shapeNumerator_pos hw.ne
    have hF : realFirstFiber A (-(v:ℤ)) = negativeRealFirstFiber A v := by
      ext k
      simp [realFirstFiber,negativeRealFirstFiber,cubicFactor,hv]
    change orbitSupport t e i=orbitSupport t e j ↔ i=j ∨
      (i∈realFirstFiber A (shapeDenominator w) ∧ j∈realFirstFiber A (shapeDenominator w))
    rw [orbitSupport_shape, orbitSupport_shape]
    change invariantSupport A (shapeDenominator w) i = invariantSupport A (shapeDenominator w) j ↔ _
    rw [hB,hF]
    exact negativeReal_support_eq_iff hA hv w.reduced hi hj
  · exact real_orbit_positive hpos hd hi hj

end LSE
