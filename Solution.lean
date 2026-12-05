/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE

/-! # Solution for Theorem 1.1 -/

@[expose] public section

namespace LSE.Solution


/-- Theorem 1.1, presented with its full type for direct inspection. -/
theorem repeated_prime_supports {R : Type*} [CommRing R] [IsReduced R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (ht : a + b = algebraMap ℚ R t) (hn : a * b = algebraMap ℚ R e)
    (he : e ≠ 0) (hquotient : ∀ j : ℕ, 0 < j → rootQuotient e a ^ j ≠ 1) :
    (∀ j : ℕ, algebraMap ℚ R (orbitDiscriminant t e j) =
      1 - (a ^ j + b ^ j) ^ 2 * algebraMap ℚ R ((4 * e ^ j)⁻¹)) ∧
    (∀ h : ℕ, algebraMap ℚ R (powerInvariant t e h) =
      (a ^ h + b ^ h) ^ 2 * algebraMap ℚ R ((e ^ h)⁻¹)) ∧ Classification t e :=
  LSE.repeated_prime_supports t e a b ht hn he hquotient

end LSE.Solution
