/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.SignedCoordinates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

/-- The primitive coordinates at a positive power of an arbitrary circular input. -/
theorem circular_orbit_primitive {t e : ℚ} (ha : quotientAperiodic t e)
    (hdisc : t^2 < 4*e) {h : ℕ} (hh : 0 < h) :
    let w := powerInvariant t e h
    (tracePolynomial (t^2/e-2) h = (shapeNumerator w : ℚ)/w.den-2) ∧
      0 < shapeNumerator w ∧ shapeNumerator w < 4*w.den ∧
      2 ≤ w.den ∧ (shapeNumerator w).Coprime w.den := by
  let w := powerInvariant t e h
  have he : 0 < e := by nlinarith [sq_nonneg t]
  have ht := (signedUnit_trace_bounds ha).1
  have hl : 0 < t^2/e := div_pos (sq_pos_of_ne_zero ht) he
  have hu : t^2/e<4 := (div_lt_iff₀ he).mpr hdisc
  have hx : |t^2/e-2|<2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hw0,hw4,hden⟩ := circular_power_primitive _ hx ha hh
  change 0 < w at hw0
  change w < 4 at hw4
  have hfrac : w = (shapeNumerator w : ℚ)/w.den := by
    simpa [shapeDenominator,not_lt.mpr hw0.le] using shapeFraction w
  refine ⟨?_,shapeNumerator_pos hw0.ne',?_,hden,w.reduced⟩
  · change tracePolynomial (t^2/e-2) h = (shapeNumerator w : ℚ)/w.den-2
    rw [←hfrac]
    dsimp [w,powerInvariant]
    ring
  · have hd : (0:ℚ) < w.den := by exact_mod_cast w.den_pos
    have hh' := (div_lt_iff₀ hd).mp (hfrac ▸ hw4 : (shapeNumerator w : ℚ)/w.den < 4)
    exact_mod_cast hh'

end LSE
