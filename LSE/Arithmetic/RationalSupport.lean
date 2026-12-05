/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Statement

@[expose] public section

set_option warningAsError true

namespace LSE

/-- The power traces of a quadratic pair with trace one and norm (b). -/
def tracePower (b : ℚ) : ℕ → ℚ
  | 0 => 2
  | 1 => 1
  | n + 2 => tracePower b (n + 1) - b * tracePower b n

/-- The trace-normalized discriminant at an index. -/
def discriminantAt (b : ℚ) (j : ℕ) : ℚ :=
  1 - tracePower b j ^ 2 / (4 * b ^ j)

def supportAt (b : ℚ) (j : ℕ) : Set ℕ :=
  {p | primeSupport (discriminantAt b j) p}

end LSE
