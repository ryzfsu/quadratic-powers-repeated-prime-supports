/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Real.NegativeClassification

@[expose] public section

set_option warningAsError true

namespace LSE


private theorem tripleFiberFamilyDenominator_gt_one (k : ℕ) :
    1 < tripleFiberFamilyDenominator k := by
  have h : 3 ^ (k + 2) = (3 : ℕ) ^ k * 9 := by rw [pow_add]; rfl
  have hpos : 0 < (3 : ℕ) ^ k := by positivity
  unfold tripleFiberFamilyDenominator
  omega

private theorem tripleFiberFamilyDenominator_pos (k : ℕ) :
    0 < tripleFiberFamilyDenominator k :=
  Nat.zero_lt_of_lt (tripleFiberFamilyDenominator_gt_one k)

/-- The rational initial shapes in the triple-fiber family are pairwise distinct. -/
theorem tripleFiberFamily_injective :
    Function.Injective (fun k : ℕ ↦ (1 : ℚ) / -(tripleFiberFamilyDenominator k : ℚ)) := by
  intro k l h
  have hkd : (tripleFiberFamilyDenominator k : ℚ) ≠ 0 := by
    exact_mod_cast (tripleFiberFamilyDenominator_pos k).ne'
  have hld : (tripleFiberFamilyDenominator l : ℚ) ≠ 0 := by
    exact_mod_cast (tripleFiberFamilyDenominator_pos l).ne'
  have hd : tripleFiberFamilyDenominator k = tripleFiberFamilyDenominator l := by
    have he := (div_eq_div_iff (neg_ne_zero.mpr hkd) (neg_ne_zero.mpr hld)).mp h
    have he' : (tripleFiberFamilyDenominator k : ℚ) = tripleFiberFamilyDenominator l := by
      linarith
    exact_mod_cast he'
  unfold tripleFiberFamilyDenominator at hd
  have hk : 0 < (3 : ℕ) ^ (k + 2) := by positivity
  have hl : 0 < (3 : ℕ) ^ (l + 2) := by positivity
  have hp : (3 : ℕ) ^ (k + 2) = 3 ^ (l + 2) := by omega
  have hinj := (pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective hp
  omega

/-- For the rational trace one and norm 1 - 3^(k+2), the first reduced
discriminant support occurs at exactly indices one, two and three. -/
theorem tripleFiberFamily_fiber (k j : ℕ) (hj : 0 < j) :
    orbitSupport 1 (-(tripleFiberFamilyDenominator k : ℚ)) 1 =
      orbitSupport 1 (-(tripleFiberFamilyDenominator k : ℚ)) j ↔
        j ∈ ({1, 2, 3} : Set ℕ) := by
  let v := tripleFiberFamilyDenominator k
  have hv : 0 < v := tripleFiberFamilyDenominator_pos k
  have hv1 : v ≠ 1 := (tripleFiberFamilyDenominator_gt_one k).ne'
  have hp : (0 : ℕ) < 3 ^ (k + 2) := by positivity
  have hvpow : (1 : ℤ) + (v : ℤ) = 3 ^ (k + 2) := by
    have h : 1 + v = (3 : ℕ) ^ (k + 2) := by
      unfold v tripleFiberFamilyDenominator
      omega
    exact_mod_cast h
  have hcubic : cubicFactor ((1 : ℤ) + v) := ⟨k + 2, Or.inl hvpow⟩
  have hbridge (n : ℕ) :
      invariantSupport 1 (-(v : ℤ)) n = orbitSupport 1 (-(v : ℚ)) n := by
    rw [invariantSupport_eq_traceSupport]
    simp only [Int.cast_one, Int.cast_neg, Int.cast_natCast]
    rfl
  rw [← hbridge 1, ← hbridge j]
  refine (negativeReal_support_one_eq_iff (by decide : 0 < (1 : ℕ)) hv
    (Nat.coprime_one_left _) hj).trans ?_
  simp [negativeRealFirstFiber, hcubic, hv1]

end LSE
