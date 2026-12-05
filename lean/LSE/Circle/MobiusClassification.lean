/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.Fibers
public import LSE.Circle.MobiusCoordinates
public import LSE.Circle.ChebyshevCoordinates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE.Circle

open Polynomial

theorem mobiusPair_exceptional_iff {y : ℚ} (hy : 0 < y) :
    mobiusPair y = (3, 5) ↔ y = 1 / 2 := by
  constructor
  · intro h
    have hn : (mobiusRatio y).num = 3 := congrArg Prod.fst h
    have hdZ : ((mobiusRatio y).den : ℤ) = 5 := congrArg Prod.snd h
    have hd : (mobiusRatio y).den = 5 := by exact_mod_cast hdZ
    have hq := Rat.num_div_den (mobiusRatio y)
    rw [hn, hd] at hq
    have hc := (div_eq_iff (show (2 : ℚ) + y ≠ 0 by positivity)).mp
      (show (2 - y) / (2 + y) = 3 / 5 by simpa [mobiusRatio] using hq.symm)
    linarith
  · intro h
    rw [h]
    decide +kernel

private theorem powered_support {y : ℚ} {g : ℕ} (k : ℕ) :
    traceSupport (|tracePolynomial y g| ^ 2 - 2) k = traceSupport (y ^ 2 - 2) (g * k) := by
  rw [← power_source, traceSupport_mul]

private theorem mobius_parts (y : ℚ) (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1) :
    let a := (mobiusPair y).1
    let b := (mobiusPair y).2
    (traceSupport (y ^ 2 - 2) 2 = traceSupport (y ^ 2 - 2) 1 ↔ b - a = 1 ∨ b - a = 2) ∧
    (traceSupport (y ^ 2 - 2) 3 = traceSupport (y ^ 2 - 2) 1 ↔
      3 * a ≠ b ∧ ∃ e : ℕ, 0 < e ∧
      ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ e) := by
  obtain ⟨hu, hv, hs, hcop⟩ := rat_parts hy hy₂ hy₁
  have hq : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by simp [Rat.num_div_den]
  have h2 := traceSupport_double_mobius_iff hu (by omega) hcop hs
  have h3 := traceSupport_triple_mobius_iff hu hv hcop hs
  rw [hq] at h2 h3
  exact ⟨h2, h3⟩

/-- Exact relative-index tests in the reduced Möbius coordinates of the source. -/
theorem circle_relative_mobius {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {g k : ℕ} (hg : 0 < g) (hk : 0 < k) :
    traceSupport (y ^ 2 - 2) (g * k) = traceSupport (y ^ 2 - 2) g ↔
      let z := |tracePolynomial y g|
      let a := (mobiusPair z).1
      let b := (mobiusPair z).2
      k = 1 ∨ (k = 2 ∧ (b - a = 1 ∨ b - a = 2)) ∨
        (k = 3 ∧ 3 * a ≠ b ∧ ∃ e : ℕ, 0 < e ∧
          ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ e) ∨
        (k = 5 ∧ (a, b) = (3, 5)) := by
  let z := |tracePolynomial y g|
  obtain ⟨hz, hz₂, hz₁⟩ := powered_range hy hy₂ hy₁ hg
  obtain ⟨h2, h3⟩ := mobius_parts z hz hz₂ hz₁
  have hc := circle_relative_carrier hy hy₂ hy₁ hg hk
  have hf (i : ℕ) : traceSupport (y ^ 2 - 2) (g * i) = traceSupport (z ^ 2 - 2) i :=
    (powered_support i).symm
  have hf1 : traceSupport (y ^ 2 - 2) g = traceSupport (z ^ 2 - 2) 1 := by
    simpa only [Nat.mul_one] using hf 1
  by_cases k1 : k = 1
  · subst k
    simp
  by_cases k2 : k = 2
  · subst k
    rw [hf, hf1]
    simpa using h2
  by_cases k3 : k = 3
  · subst k
    rw [hf, hf1]
    simpa using h3
  by_cases k5 : k = 5
  · subst k
    have hh : mobiusPair z = (3, 5) ↔ g = 1 ∧ y = 1 / 2 := by
      rw [mobiusPair_exceptional_iff hz]
      constructor
      · intro h
        have hpull := tracePolynomial_exceptional_pullback hg h
        exact ⟨hpull.1, by simpa [abs_of_pos hy] using hpull.2⟩
      · rintro ⟨hg, h⟩
        simpa [z, hg, tracePolynomial, abs_of_pos hy] using h
    simpa [z, hh] using hc
  simp [k1, k2, k3, k5] at hc ⊢
  exact hc

end LSE.Circle
