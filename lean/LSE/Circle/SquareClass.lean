/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.PrimitiveCoordinates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

theorem square_invariant_iff_square_norm {t e : ℚ} (ht : t≠0) (he : e≠0) :
    (∃ y : ℚ, 0 < y ∧ t^2/e=y^2) ↔ (∃ r : ℚ, 0 < r ∧ e=r^2) := by
  constructor
  · rintro ⟨y,hy,hw⟩
    refine ⟨|t/y|,abs_pos.mpr (div_ne_zero ht hy.ne'),?_⟩
    rw [sq_abs,div_pow,←hw]
    field_simp
  · rintro ⟨r,hr,rfl⟩
    exact ⟨|t/r|,abs_pos.mpr (div_ne_zero ht hr.ne'),by rw [sq_abs,div_pow]⟩

end LSE
