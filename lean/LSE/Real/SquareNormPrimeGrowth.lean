/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddLehmer
public import LSE.Real.SquareNorm

@[expose] public section

set_option warningAsError true

namespace LSE


private theorem negativeDifferenceQuotient_two_step (u v n : ℕ) :
    (negativeDifferenceQuotient u v (n + 4) : ℤ) =
      ((u : ℤ) ^ 2 + 2 * (v : ℤ) ^ 2) * negativeDifferenceQuotient u v (n + 2) -
        (v : ℤ) ^ 4 * negativeDifferenceQuotient u v n := by
  have h (k : ℕ) :
      (negativeDifferenceQuotient u v (k + 2) : ℤ) =
        (u : ℤ) * negativeDifferenceQuotient u v (k + 1) +
          (v : ℤ) ^ 2 * negativeDifferenceQuotient u v k := by
    rw [negativeDifferenceQuotient]
    push_cast
    rfl
  have h₀ := h n
  have h₁ := h (n + 1)
  have h₂ := h (n + 2)
  rw [show n + 1 + 2 = n + 2 + 1 by omega] at h₁
  rw [show n + 2 + 2 = n + 4 by omega] at h₂
  linear_combination h₂ + (u : ℤ) * h₁ - (v : ℤ) ^ 2 * h₀

theorem oddLehmer_negativeSquare_eq (u v m : ℕ) :
    oddLehmer ((u : ℤ) ^ 2) (-((v : ℤ) ^ 2)) m =
      (negativeDifferenceQuotient u v (2 * m + 1) : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer, negativeDifferenceQuotient]
  | one =>
      norm_num [oddLehmer, negativeDifferenceQuotient]
      ring
  | more m hm hm' =>
      rw [oddLehmer, hm, hm',
        show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega,
        show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        negativeDifferenceQuotient_two_step]
      ring

theorem negativeSquare_traceSupport_eq_largePrime_iff {u v p : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (traceSupport (-((u : ℚ) ^ 2) / (v : ℚ) ^ 2 - 2) p =
      traceSupport (-((u : ℚ) ^ 2) / (v : ℚ) ^ 2 - 2) 1) ↔
        p = 5 ∧ u = 1 ∧ v = 1 := by
  constructor
  · intro hs
    have hpodd := hp.odd_of_ne_two (by omega)
    obtain ⟨m, rfl⟩ := hpodd
    let A : ℤ := (u : ℤ) ^ 2
    let B : ℤ := -((v : ℤ) ^ 2)
    have hB : B ≠ 0 := by
      have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
      exact neg_ne_zero.mpr (pow_ne_zero _ hv')
    have hAB : A.natAbs.Coprime B.natAbs := by
      simpa [A, B, Int.natAbs_pow] using (hc.pow_left 2).pow_right 2
    have hs' : traceSupport ((A : ℚ) / B - 2) (2 * m + 1) =
        traceSupport ((A : ℚ) / B - 2) 1 := by
      simpa [A, B, div_neg, neg_div] using hs
    have hL := oddLehmer_natAbs_of_traceSupport_eq hB hAB m hp hp5 hs'
    dsimp [A, B] at hL
    rw [oddLehmer_negativeSquare_eq, Int.natAbs_natCast] at hL
    have htest : negativeSquarePrimeCriterion u v (2 * m + 1) := Or.inr (Or.inr ⟨hp5, hL⟩)
    rcases (negativeSquarePrimeCriterion_iff hu hv hc hp).mp htest with h | ⟨h, hu, hv⟩
    · omega
    · exact ⟨by omega, hu, hv⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have h₁ : ((2 - tracePolynomial (-3 : ℚ) 1) / 4).num.natAbs = 5 := by decide +kernel
    have h₅ : ((2 - tracePolynomial (-3 : ℚ) 5) / 4).num.natAbs = 5 ^ 3 := by decide +kernel
    have hx : -(((1 : ℕ) : ℚ) ^ 2) / ((1 : ℕ) : ℚ) ^ 2 - 2 = -3 := by norm_num
    rw [hx]
    ext q
    simp only [traceSupport, Set.mem_ofPred_eq, primeSupport, h₁, h₅]
    exact and_congr_right fun hq ↦ ⟨hq.dvd_of_dvd_pow, fun h ↦ dvd_pow h (by decide)⟩

private theorem tracePolynomial_pair_real (a b : ℝ) (h : a * b = 1) (j : ℕ) :
    tracePolynomial (a + b) j = a ^ j + b ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n h₀ h₁ =>
    rw [tracePolynomial, h₀, h₁]
    calc
      _ = (a + b) * (a ^ (n + 1) + b ^ (n + 1)) -
          (a * b) * (a ^ n + b ^ n) := by rw [h, one_mul]
      _ = _ := by simp only [pow_succ]; ring

private theorem tracePolynomial_cast_real (x : ℚ) (j : ℕ) :
    ((tracePolynomial x j : ℚ) : ℝ) = tracePolynomial (x : ℝ) j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n h₀ h₁ => simp [tracePolynomial, Rat.cast_sub, Rat.cast_mul, h₀, h₁]

theorem tracePolynomial_negativeSquare {u v : ℕ} (hv : 0 < v) (j : ℕ) :
    tracePolynomial (-((u : ℚ) ^ 2) / (v : ℚ) ^ 2 - 2) j =
      (-1 : ℚ) ^ j * ((negativeTraceNumerator u v j : ℚ) / (v : ℚ) ^ j) ^ 2 - 2 := by
  let d : ℝ := Real.sqrt ((u : ℝ) ^ 2 + 4 * (v : ℝ) ^ 2)
  let a : ℝ := ((u : ℝ) + d) / 2
  let b : ℝ := ((u : ℝ) - d) / 2
  have hd : d ^ 2 = (u : ℝ) ^ 2 + 4 * (v : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hab' : a + b = (u : ℝ) := by dsimp [a, b]; ring
  have hab : a * b = -((v : ℝ) ^ 2) := by dsimp [a, b]; linear_combination -hd / 4
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hne : a * b ≠ 0 := hab ▸ neg_ne_zero.mpr (pow_ne_zero _ hvR)
  have ha := left_ne_zero_of_mul hne
  have hb := right_ne_zero_of_mul hne
  have hsum : (negativeTraceNumerator u v j : ℝ) = a ^ j + b ^ j := by
    induction j using Nat.twoStepInduction with
    | zero => norm_num [negativeTraceNumerator]
    | one => simpa [negativeTraceNumerator] using hab'.symm
    | more n h₀ h₁ =>
      rw [negativeTraceNumerator]
      push_cast
      rw [h₀, h₁, ← hab', ← neg_neg ((v : ℝ) ^ 2), ← hab]
      simp only [pow_succ]
      ring
  have hnorm : (a / b) * (b / a) = 1 := by field_simp
  have htrace : a / b + b / a = -((u : ℝ) ^ 2) / (v : ℝ) ^ 2 - 2 := by
    calc
      _ = (a + b) ^ 2 / (a * b) - 2 := by field_simp; ring
      _ = _ := by rw [hab', hab]; ring
  apply Rat.cast_injective (α := ℝ)
  rw [tracePolynomial_cast_real]
  push_cast
  rw [← htrace, tracePolynomial_pair_real _ _ hnorm j, hsum]
  simp only [div_pow]
  have hj : a ^ j * b ^ j = (-1 : ℝ) ^ j * ((v : ℝ) ^ j) ^ 2 := by
    rw [← mul_pow, hab, neg_eq_neg_one_mul, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have hb' : b ^ j ≠ 0 := pow_ne_zero _ hb
  have ha' : a ^ j ≠ 0 := pow_ne_zero _ ha
  have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    _ = (a ^ j + b ^ j) ^ 2 / (a ^ j * b ^ j) - 2 := by
      field_simp [ha', hb']
      ring
    _ = _ := by
      rw [hj]
      have hsne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have hinv : ((-1 : ℝ) ^ j)⁻¹ = (-1 : ℝ) ^ j := by
        rw [← one_div, div_eq_iff hsne, ← pow_two]
        exact hs.symm
      simp only [div_eq_mul_inv, mul_inv_rev, hinv]
      ring

theorem traceSupport_negativeSquare {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (j : ℕ) :
    traceSupport (-((u : ℚ) ^ 2) / (v : ℚ) ^ 2 - 2) j = negativeSquareSupport u v j := by
  unfold traceSupport negativeSquareSupport supportAt
  rw [tracePolynomial_negativeSquare hv, negativeSquare_discriminant hu hv]
  have hsign : ((-1 : ℚ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hne : (-1 : ℚ) ^ j ≠ 0 := by positivity
  ext p
  simp only [Set.mem_ofPred_eq]
  have hfrac : (2 - ((-1 : ℚ) ^ j *
      ((negativeTraceNumerator u v j : ℚ) / (v : ℚ) ^ j) ^ 2 - 2)) / 4 =
        1 - ((negativeTraceNumerator u v j : ℚ) / (v : ℚ) ^ j) ^ 2 /
          (4 * (-1 : ℚ) ^ j) := by
    let t := (negativeTraceNumerator u v j : ℚ) / (v : ℚ) ^ j
    change (2 - ((-1 : ℚ) ^ j * t ^ 2 - 2)) / 4 = 1 - t ^ 2 / (4 * (-1 : ℚ) ^ j)
    field_simp
    linear_combination -t ^ 2 * hsign
  rw [hfrac]

end LSE
