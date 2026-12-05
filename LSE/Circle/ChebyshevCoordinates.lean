/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.RationalSupport

@[expose] public section

set_option warningAsError true

namespace LSE

open Polynomial

/-- For a norm-one pair the actual power trace is twice the Chebyshev evaluation
at the original half trace, with the same index. -/
theorem normOne_powerTrace {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℚ) (a b : R) (htrace : a + b = algebraMap ℚ R (2 * r))
    (hnorm : a * b = 1) (j : ℕ) :
    algebraMap ℚ R (2 * (Chebyshev.T ℚ (j : ℤ)).eval r) = a ^ j + b ^ j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    change algebraMap ℚ R (2 * (Chebyshev.T ℚ 0).eval r) = a ^ 0 + b ^ 0
    rw [Chebyshev.T_zero]
    norm_num
    exact map_ofNat (algebraMap ℚ R) 2
  | one => simpa [Chebyshev.T_one] using htrace.symm
  | more n hn hn' =>
    have hrec : (Chebyshev.T ℚ ((n + 2 : ℕ) : ℤ)).eval r =
        2 * r * (Chebyshev.T ℚ ((n + 1 : ℕ) : ℤ)).eval r -
          (Chebyshev.T ℚ (n : ℤ)).eval r := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Chebyshev.T_add_two,
        eval_sub, eval_mul, eval_X, eval_ofNat]
    rw [hrec, mul_sub, mul_left_comm 2 (2 * r), map_sub, map_mul (algebraMap ℚ R) (2 * r),
      hn, hn', ← htrace]
    calc
      _ = (a + b) * (a ^ (n + 1) + b ^ (n + 1)) -
          (a * b) * (a ^ n + b ^ n) := by rw [hnorm, one_mul]
      _ = _ := by simp only [pow_succ]; ring

end LSE
