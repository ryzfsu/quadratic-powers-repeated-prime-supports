/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Power.IntegerCriterion

@[expose] public section

set_option warningAsError true

namespace LSE

private theorem difference_power_stride_two {R : Type*} [CommRing R] (u v : R) (n : ℕ) :
    u ^ (n + 4) - v ^ (n + 4) =
      (u ^ 2 + v ^ 2) * (u ^ (n + 2) - v ^ (n + 2)) -
      (u * v) ^ 2 * (u ^ n - v ^ n) := by
  simp only [pow_add]
  ring

/-- The odd recurrence gives the numerator of the classical odd quotient. -/
theorem oddLehmer_mul_root_difference {R : Type*} [CommRing R] (A B u v : R)
    (hA : (u + v) ^ 2 = A) (hB : u * v = B) (m : ℕ) :
    (u - v) * oddLehmer A B m = u ^ (2 * m + 1) - v ^ (2 * m + 1) := by
  have htrace : A - 2 * B = u ^ 2 + v ^ 2 := by rw [← hA, ← hB]; ring
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one =>
      norm_num [oddLehmer]
      rw [← hA, ← hB]
      ring
  | more m h₀ h₁ =>
      calc
        _ = (A - 2 * B) * ((u - v) * oddLehmer A B (m + 1)) -
            B ^ 2 * ((u - v) * oddLehmer A B m) := by rw [oddLehmer]; ring
        _ = _ := by
          rw [h₀, h₁, htrace, ← hB]
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
            show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega]
          exact (difference_power_stride_two u v (2 * m + 1)).symm

end LSE
