/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.PrimitiveCoordinates
public import LSE.Power.CoprimeMultipliers

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

theorem circular_orbit_coprime_step_ne {t e : ℚ} (ha : quotientAperiodic t e)
    (hd : t^2<4*e) {q h m : ℕ} (hh : 0 < h) (hq : 3≤q)
    (hp : (2*m+1).Prime) (hp5 : 5≤2*m+1) (hc : q.Coprime (2*m+1))
    (hb : q*(2*m+1) ≤ (powerInvariant t e h).den^m) :
    orbitSupport t e ((q*h)*(2*m+1)) ≠ orbitSupport t e (q*h) := by
  obtain ⟨hx,hA,h4,hB,hAB⟩ := circular_orbit_primitive ha hd hh
  exact circular_coprime_powered_step_at_source_ne _ hx hA h4 hB hAB hq hp hp5 hc hb

private theorem orbit_step_ne_of_power_ne {t e : ℚ} {q h p : ℕ}
    (H : traceSupport (tracePolynomial (t^2/e-2) h) (q*p) ≠
         traceSupport (tracePolynomial (t^2/e-2) h) q) :
    orbitSupport t e ((q*h)*p) ≠ orbitSupport t e (q*h) := by
  rw [traceSupport_mul,traceSupport_mul] at H
  change traceSupport (t^2/e-2) _ ≠ traceSupport (t^2/e-2) _
  simpa only [←mul_assoc,mul_comm h q] using H

theorem circular_orbit_small_source_ne {t e : ℚ} (ha : quotientAperiodic t e)
    (hd : t^2<4*e) {q h m : ℕ} (hh : 0 < h) (hq2 : 2≤q) (hq13 : q≤13)
    (hp : (2*m+1).Prime) (hp17 : 17≤2*m+1) :
    orbitSupport t e ((q*h)*(2*m+1)) ≠ orbitSupport t e (q*h) := by
  rcases eq_or_lt_of_le hq2 with hq|hq
  · subst q
    intro H
    have H' := (circular_orbit_even_prime_step_iff ha hd hh hp (by omega)).mp H
    omega
  · obtain ⟨hx,hA,h4,hB,hAB⟩ := circular_orbit_primitive ha hd hh
    apply orbit_step_ne_of_power_ne
    rw [hx]
    exact circular_coprime_powered_step_small_q_ne hA h4 hB hAB hq hq13 hp hp17

theorem circular_orbit_cube_step_ne {t e : ℚ} (ha : quotientAperiodic t e)
    (hd : t^2<4*e) {h m : ℕ} (hh : 0 < h) (hp : (2*m+1).Prime) (hp11 : 11≤2*m+1) :
    orbitSupport t e ((3*h)*(2*m+1)) ≠ orbitSupport t e (3*h) := by
  obtain ⟨hx,hA,h4,hB,hAB⟩ := circular_orbit_primitive ha hd hh
  apply orbit_step_ne_of_power_ne
  rw [hx]
  exact circular_coprime_cube_step_ne hA h4 hB hAB hp hp11

end LSE
