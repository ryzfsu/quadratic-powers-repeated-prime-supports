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

/-- Prime support of the same-index discriminant, using the quotient trace x=z+z⁻¹. -/
def traceSupport (x : ℚ) (j : ℕ) : Set ℕ :=
  {p | LSE.primeSupport ((2 - tracePolynomial x j) / 4) p}

end LSE
