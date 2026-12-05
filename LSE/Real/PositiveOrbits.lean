/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.PrimitiveCoordinates
public import LSE.Real.PositiveClassification

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE

theorem orbitSupport_shape (t e : ℚ) (n : ℕ) :
    orbitSupport t e n = invariantSupport (shapeNumerator (t^2/e))
        (shapeDenominator (t^2/e)) n := by
  rw [invariantSupport_eq_traceSupport]
  change traceSupport (t^2/e-2) n = traceSupport _ n
  congr 2
  exact shapeFraction _

theorem real_orbit_positive {t e : ℚ} (he : 0 < e) (hd : 4*e<t^2)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let w := t^2/e
    let R := realFirstFiber (shapeNumerator w) (shapeDenominator w)
    orbitSupport t e i = orbitSupport t e j ↔ i=j ∨ (i∈R ∧ j∈R) := by
  let w := t^2/e
  let A := shapeNumerator w
  let v := w.den
  have hw : 4 < w := (lt_div_iff₀ he).mpr hd
  have hB : shapeDenominator w=(v:ℤ) := by
    simp [shapeDenominator,show ¬w<0 by linarith,v]
  have hfrac : w=(A:ℚ)/v := by simpa only [hB,Int.cast_natCast] using shapeFraction w
  have hv : 0 < v := w.den_pos
  have hAv : 4*v<A := by
    have hh := (lt_div_iff₀ (show (0:ℚ)<v by exact_mod_cast hv)).mp
      (hfrac ▸ hw : 4<(A:ℚ)/v)
    exact_mod_cast hh
  change orbitSupport t e i = orbitSupport t e j ↔
    i=j ∨ (i∈realFirstFiber A (shapeDenominator w) ∧ j∈realFirstFiber A (shapeDenominator w))
  rw [orbitSupport_shape, orbitSupport_shape]
  change invariantSupport A (shapeDenominator w) i = invariantSupport A (shapeDenominator w) j ↔ _
  rw [hB,positiveReal_support_eq_iff hv hAv w.reduced hi hj]
  have hpos : (0:ℤ)<v := by exact_mod_cast hv
  simp only [realFirstFiber,Set.mem_ofPred_eq,cubicFactor,not_lt.mpr hpos.le,false_and,
    and_false,or_false,false_or,show (v:ℤ)≠ -1 by omega]
  constructor
  · rintro (rfl | ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl,Or.inr ⟨rfl,h⟩⟩
    · exact Or.inr ⟨Or.inr ⟨rfl,h⟩,Or.inl rfl⟩
  · rintro (rfl | ⟨(rfl | ⟨rfl,h⟩),(rfl | ⟨rfl,h'⟩)⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,h'⟩
    · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,h⟩
    · exact Or.inl rfl

end LSE
