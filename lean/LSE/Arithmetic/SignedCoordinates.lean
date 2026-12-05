/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.RootPairs

@[expose] public section

set_option warningAsError true

namespace LSE

theorem shapeFraction (w : ℚ) :
    w = ((shapeNumerator w : ℕ) : ℚ) / ((shapeDenominator w : ℤ) : ℚ) := by
  have hf : |w| = (w.num.natAbs:ℚ)/w.den := by
    have he := congrArg abs (Rat.num_div_den w)
    rw [abs_div, abs_of_pos (by exact_mod_cast w.den_pos : (0:ℚ)<w.den)] at he
    rw [he.symm]
    congr 1
    cases hnum : w.num with
    | ofNat n => simp
    | negSucc n => simp; rw [abs_of_nonpos (by linarith : (-1:ℚ) + -(n:ℚ) ≤ 0)]; ring
  by_cases h : w < 0
  · simp only [shapeNumerator,shapeDenominator,h, ↓reduceIte,Int.cast_neg,Int.cast_natCast,div_neg]
    rw [← hf, abs_of_neg h, neg_neg]
  · simpa [shapeNumerator,shapeDenominator,h,abs_of_nonneg (le_of_not_gt h)] using hf

theorem shapeNumerator_pos {w : ℚ} (hw : w≠0) : 0 < shapeNumerator w := by
  by_contra! h
  have hh : shapeNumerator w=0 := Nat.eq_zero_of_le_zero h
  apply hw
  simpa only [hh,Nat.cast_zero,zero_div] using shapeFraction w

theorem tracePolynomial_neg_input (x : ℚ) (n : ℕ) :
    tracePolynomial (-x) n = (-1)^n * tracePolynomial x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n ih ih' =>
    simp only [tracePolynomial, ih, ih', pow_succ]
    ring

theorem tracePolynomial_abs_input (x : ℚ) (n : ℕ) :
    |tracePolynomial |x| n| = |tracePolynomial x n| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, tracePolynomial_neg_input, abs_mul, abs_pow]
    norm_num

theorem circular_power_primitive (x : ℚ) (hx : |x|<2)
    (ha : ∀ n : ℕ, 0 < n → tracePolynomial x n ≠ 2) {h : ℕ} (hh : 0 < h) :
    let w := tracePolynomial x h+2
    0 < w ∧ w < 4 ∧ 2 ≤ w.den := by
  have hz : x ≠ 0 := by rintro rfl; apply ha 4 (by decide); norm_num [tracePolynomial]
  have hu : |x| ≠ 1 := by
    intro he
    rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp he with he|he
    · apply ha 6 (by decide); norm_num [tracePolynomial,he]
    · apply ha 3 (by decide); norm_num [tracePolynomial,he]
  obtain ⟨hp,hupp,hone⟩ := Circle.powered_range (abs_pos.mpr hz) hx hu hh
  rw [tracePolynomial_abs_input] at hp hupp hone
  have hs := abs_lt.mp hupp
  let w := tracePolynomial x h+2
  have h0 : 0 < w := by dsimp [w]; linarith [hs.1]
  have h4 : w < 4 := by dsimp [w]; linarith [hs.2]
  refine ⟨h0,h4,?_⟩
  change 2 ≤ w.den
  by_contra! hn
  have hd : w.den=1 := by have := w.den_pos; omega
  have hw : w = (w.num:ℚ) := by rw [←Rat.num_div_den w,hd]; norm_num
  have hlow : 0 < w.num := by exact_mod_cast (hw ▸ h0 : 0 < (w.num:ℚ))
  have hhigh : w.num < 4 := by exact_mod_cast (hw ▸ h4 : (w.num:ℚ)<4)
  have hxw : tracePolynomial x h=(w.num:ℚ)-2 := by change tracePolynomial x h+2=_ at hw; linarith
  interval_cases hnum : w.num
  · norm_num [hxw] at hone
  · norm_num [hxw] at hp
  · norm_num [hxw] at hone

end LSE
