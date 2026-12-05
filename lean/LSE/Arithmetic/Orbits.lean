/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.GreatestCommonDivisor
public import LSE.Arithmetic.Descent

@[expose] public section

set_option warningAsError true

namespace LSE

end LSE

namespace LSE

/-- Nontorsion of the quotient in rational coordinates. -/
def quotientAperiodic (t e : ℚ) : Prop :=
  ∀ n : ℕ, 0 < n → tracePolynomial (t^2/e-2) n ≠ 2

/-- A signed unit with nontorsion quotient has nonzero trace, and norm one excludes
the three rational finite-orbit half-trace magnitudes. -/
theorem signedUnit_trace_bounds {t e : ℚ} (ha : quotientAperiodic t e) :
    t ≠ 0 ∧ (e=1 → |t|≠1 ∧ |t|≠2) := by
  constructor
  · intro ht
    subst t
    apply ha 2 (by decide)
    norm_num [tracePolynomial]
  · intro heone
    subst e
    constructor
    · intro hone
      have hs : t^2=1 := by rw [← sq_abs t, hone]; norm_num
      apply ha 3 (by decide)
      norm_num [tracePolynomial, hs]
    · intro htwo
      have hs : t^2=4 := by rw [← sq_abs t, htwo]; norm_num
      apply ha 1 (by decide)
      norm_num [tracePolynomial, hs]

end LSE

namespace LSE

/-- A nonzero rational trace supplies positive, coprime coordinates simultaneously
for the circular, hyperbolic and negative unit classifiers. -/
theorem trace_coordinates {t : ℚ} (ht : t ≠ 0) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ |t| = (u : ℚ)/v := by
  refine ⟨t.num.natAbs,t.den,?_,t.den_pos,t.reduced,?_⟩
  · by_contra! h
    have hn : t.num = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply ht
    rw [← Rat.num_div_den t,hn]
    simp
  · have h := congrArg abs (Rat.num_div_den t)
    rw [abs_div, abs_of_pos (by exact_mod_cast t.den_pos : (0:ℚ)<t.den)] at h
    rw [h.symm]
    congr 1
    cases z : t.num with
    | ofNat n => simp
    | negSucc n => simp; rw [abs_of_nonpos (by linarith : (-1:ℚ) + -(n:ℚ) ≤ 0)]; ring

end LSE
