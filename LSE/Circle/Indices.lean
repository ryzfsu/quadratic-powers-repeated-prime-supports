/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.MobiusClassification
public import LSE.Arithmetic.RootPairs
public import LSE.Circle.Multiplicity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

theorem circular_support_eq_iff {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    traceSupport (y^2-2) i = traceSupport (y^2-2) j ↔
      let d := i.gcd j
      circularRelativeTest y d (i/d) ∧ circularRelativeTest y d (j/d) := by
  let d := i.gcd j
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hi
  have hdi : d ∣ i := Nat.gcd_dvd_left _ _
  have hdj : d ∣ j := Nat.gcd_dvd_right _ _
  have hq (n : ℕ) (hn : 0 < n) (h : d ∣ n) :
      traceSupport (y^2-2) n = traceSupport (y^2-2) d ↔ circularRelativeTest y d (n/d) := by
    have hprod : d*(n/d)=n := Nat.mul_div_cancel' h
    have hpos : 0 < n/d := by
      by_contra! hz
      have hzero : n/d=0 := Nat.eq_zero_of_le_zero hz
      rw [hzero, Nat.mul_zero] at hprod
      omega
    simpa only [hprod, circularRelativeTest] using Circle.circle_relative_mobius hy hy₂ hy₁ hd hpos
  change _ ↔ circularRelativeTest y d (i/d) ∧ circularRelativeTest y d (j/d)
  rw [←hq i hi hdi, ←hq j hj hdj]
  constructor
  · intro hs
    have hmeet := traceSupport_gcd (y^2-2) i j
    rw [hs, Set.inter_self] at hmeet
    exact ⟨hs.trans hmeet.symm, hmeet.symm⟩
  · rintro ⟨h1,h2⟩
    exact h1.trans h2.symm

/-- A nonperiodic circular quotient stays in the open interval with nonintegral
trace. The even reindexing then supplies a square invariant at any source. -/
theorem circular_even_prime_step_iff {x : ℚ} (hx : |x| < 2)
    (hn : ∀ j : ℕ, 0 < j → tracePolynomial x j ≠ 2)
    {h p : ℕ} (hh : 0 < h) (hp : p.Prime) (hp5 : 5 ≤ p) :
    traceSupport x ((2*h)*p) = traceSupport x (2*h) ↔
      p=5 ∧ h=1 ∧ (x+2=3/2 ∨ x+2=5/2) := by
  have h0 : x ≠ 0 := by rintro rfl; apply hn 4 (by decide); norm_num [tracePolynomial]
  have h1 : |x| ≠ 1 := by
    intro he
    rcases (abs_eq (by norm_num : (0:ℚ)≤1)).mp he with h|h
    · apply hn 6 (by decide)
      norm_num [tracePolynomial,h]
    · apply hn 3 (by decide)
      norm_num [tracePolynomial,h]
  have hmove (j : ℕ) : traceSupport (|x|^2-2) j = traceSupport x (2*j) := by
    rw [sq_abs, show x^2-2=tracePolynomial x 2 from (Circle.tracePolynomial_two x).symm]
    exact traceSupport_mul x 2 j
  have hcarrier := Circle.circle_relative_carrier (abs_pos.mpr h0) hx h1 hh hp.pos
  rw [hmove, hmove, ←Nat.mul_assoc] at hcarrier
  rw [hcarrier]
  have hcoord : |x|=1/2 ↔ x+2=3/2 ∨ x+2=5/2 := by
    rw [abs_eq (by norm_num : (0:ℚ)≤1/2)]
    constructor
    · rintro (h|h)
      · right; linarith
      · left; linarith
    · rintro (h|h)
      · right; linarith
      · left; linarith
  dsimp only
  rw [hcoord]
  constructor
  · rintro (h | ⟨h,_⟩ | ⟨h,_⟩ | h) <;> omega
  · exact fun h => Or.inr (Or.inr (Or.inr h))

end LSE
