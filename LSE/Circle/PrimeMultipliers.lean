/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddLehmer

@[expose] public section

set_option warningAsError true

namespace LSE

/-- Integral coordinates for the odd half-angle power at index `2*m+1`. -/
def circleHalfAngleCoordinates (u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 =>
      let c := circleHalfAngleCoordinates u v m
      (u * c.1 - v * c.2, v * c.1)

/-- The two signed half-angle factors, with primitive trace coordinate `u/v`. -/
def circleHalfAngleFactors (u v : ℤ) (m : ℕ) : ℤ × ℤ :=
  let c := circleHalfAngleCoordinates u v m
  (c.1 - c.2, c.1 + c.2)

theorem circleHalfAngleFactors_mul (u v : ℤ) (m : ℕ) :
    (circleHalfAngleFactors u v m).1 * (circleHalfAngleFactors u v m).2 =
      oddLehmer (u ^ 2) (v ^ 2) m := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [circleHalfAngleFactors, circleHalfAngleCoordinates, oddLehmer]
  | one =>
      norm_num [circleHalfAngleFactors, circleHalfAngleCoordinates, oddLehmer]
      ring
  | more m h0 h1 =>
      rw [oddLehmer, ← h0, ← h1]
      simp only [circleHalfAngleFactors, circleHalfAngleCoordinates]
      ring

theorem circleHalfAngleFactors_norm (u v : ℤ) (m : ℕ) :
    (2 * v + u) * (circleHalfAngleFactors u v m).1 ^ 2 +
      (2 * v - u) * (circleHalfAngleFactors u v m).2 ^ 2 =
        4 * v ^ (2 * m + 1) := by
  induction m with
  | zero => simp [circleHalfAngleFactors, circleHalfAngleCoordinates]; ring
  | succ m ih =>
      have he : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [he, pow_add, ← mul_assoc, ← ih]
      simp only [circleHalfAngleFactors, circleHalfAngleCoordinates]
      ring

/-- A supported odd-prime step on a circular input forces a small denominator. -/
theorem circle_traceSupport_largePrime_bound {u v m : ℕ}
    (huv : u < 2 * v) (hcop : u.Coprime v) (hp : (2 * m + 1).Prime)
    (hp5 : 5 ≤ 2 * m + 1)
    (hS : traceSupport (((u : ℚ) / v) ^ 2 - 2) (2 * m + 1) =
      traceSupport (((u : ℚ) / v) ^ 2 - 2) 1) :
    v ^ (2 * m) ≤ (2 * m + 1) ^ 2 := by
  let p := 2 * m + 1
  let factors := circleHalfAngleFactors (u : ℤ) (v : ℤ) m
  have hv : 0 < v := by omega
  have hvz : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have hcop' : ((u : ℤ) ^ 2).natAbs.Coprime ((v : ℤ) ^ 2).natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using (hcop.pow_left 2).pow_right 2
  have hquotient : ((↑((u : ℤ) ^ 2) : ℚ) / ↑((v : ℤ) ^ 2) - 2) =
      (((u : ℚ) / v) ^ 2 - 2) := by
    push_cast
    rw [div_pow]
  have hL := oddLehmer_natAbs_of_traceSupport_eq (pow_ne_zero 2 hvz) hcop' m hp hp5
    (by rwa [hquotient])
  have hprod : factors.1.natAbs * factors.2.natAbs = 1 ∨
      factors.1.natAbs * factors.2.natAbs = p := by
    simpa only [← Int.natAbs_mul, factors, circleHalfAngleFactors_mul] using hL
  have hprodpos : 0 < factors.1.natAbs * factors.2.natAbs := by
    rcases hprod with h | h <;> omega
  have hprodle : factors.1.natAbs * factors.2.natAbs ≤ p := by
    rcases hprod with h | h <;> omega
  have hF : factors.1.natAbs ≤ p := le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by simp [h] at hprodpos)) hprodle
  have hG : factors.2.natAbs ≤ p := le_trans
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h => by simp [h] at hprodpos)) hprodle
  have hsquare (a : ℤ) (ha : a.natAbs ≤ p) : a ^ 2 ≤ (p : ℤ) ^ 2 := by
    have hn : a.natAbs ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left ha 2
    have hz : (a.natAbs : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by exact_mod_cast hn
    simpa only [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (sq_nonneg a)] using hz
  have huvz : (u : ℤ) < 2 * (v : ℤ) := by exact_mod_cast huv
  have hnorm :
      (2 * (v : ℤ) + u) * factors.1 ^ 2 + (2 * (v : ℤ) - u) * factors.2 ^ 2 =
        4 * (v : ℤ) ^ p := circleHalfAngleFactors_norm _ _ m
  have hsize : 4 * (v : ℤ) ^ p ≤ 4 * (v : ℤ) * (p : ℤ) ^ 2 := calc
    4 * (v : ℤ) ^ p = _ := hnorm.symm
    _ ≤ (2 * (v : ℤ) + u) * (p : ℤ) ^ 2 + (2 * (v : ℤ) - u) * (p : ℤ) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hsquare _ hF) (by positivity))
        (mul_le_mul_of_nonneg_left (hsquare _ hG) (sub_nonneg.mpr huvz.le))
    _ = _ := by ring
  rw [show p = 2 * m + 1 from rfl, pow_succ (v : ℤ) (2 * m)] at hsize
  have hcancel : (v : ℤ) ^ (2 * m) * (4 * (v : ℤ)) ≤
      ((2 * m + 1 : ℕ) : ℤ) ^ 2 * (4 * (v : ℤ)) := by
    linear_combination hsize
  have hv4 : (0 : ℤ) < 4 * (v : ℤ) := by positivity
  exact_mod_cast (le_of_mul_le_mul_right hcancel hv4)

private theorem square_lt_three_pow (n : ℕ) : (n + 5) ^ 2 < 3 ^ (n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [show n + 1 + 4 = n + 4 + 1 by omega, pow_succ 3 (n + 4)]
      have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
      have hstep : ((n : ℤ) + 1 + 5) ^ 2 ≤ 3 * ((n : ℤ) + 5) ^ 2 := by
        nlinarith [sq_nonneg (n : ℤ)]
      have hstep' : (n + 1 + 5) ^ 2 ≤ 3 * (n + 5) ^ 2 := by exact_mod_cast hstep
      exact hstep'.trans_lt (by simpa only [Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3))

private theorem square_lt_two_pow (n : ℕ) : (n + 7) ^ 2 < 2 ^ (n + 6) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ 2 (n + 6)]
      have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
      have hstep : ((n : ℤ) + 1 + 7) ^ 2 ≤ 2 * ((n : ℤ) + 7) ^ 2 := by
        nlinarith [sq_nonneg (n : ℤ)]
      have hstep' : (n + 1 + 7) ^ 2 ≤ 2 * (n + 7) ^ 2 := by exact_mod_cast hstep
      exact hstep'.trans_lt (by simpa only [Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2))

private theorem circle_largePrime_candidates {v m : ℕ} (hv : 2 ≤ v)
    (hp5 : 5 ≤ 2 * m + 1) (h : v ^ (2 * m) ≤ (2 * m + 1) ^ 2) : v = 2 ∧ m = 2 := by
  have hv2 : v = 2 := by
    by_contra! hne
    have h3 : 3 ≤ v := by omega
    have hpow := square_lt_three_pow (2 * m - 4)
    rw [show 2 * m - 4 + 5 = 2 * m + 1 by omega,
      show 2 * m - 4 + 4 = 2 * m by omega] at hpow
    exact (hpow.trans_le ((Nat.pow_le_pow_left h3 _).trans h)).false
  refine ⟨hv2, ?_⟩
  by_contra! hne
  have hpow := square_lt_two_pow (2 * m - 6)
  rw [show 2 * m - 6 + 7 = 2 * m + 1 by omega,
    show 2 * m - 6 + 6 = 2 * m by omega] at hpow
  exact (hpow.trans_le ((Nat.pow_le_pow_left hv _).trans h)).false

private theorem circle_one_half_fifth :
    traceSupport (((1 : ℚ) / 2) ^ 2 - 2) 5 = traceSupport (((1 : ℚ) / 2) ^ 2 - 2) 1 := by
  have h5 : (((2 - tracePolynomial (((1 : ℚ) / 2) ^ 2 - 2) 5) / 4).num.natAbs) =
      3 * 5 ^ 3 := by decide +kernel
  have h1 : (((2 - tracePolynomial (((1 : ℚ) / 2) ^ 2 - 2) 1) / 4).num.natAbs) =
      3 * 5 := by decide +kernel
  ext q
  simp only [traceSupport, Set.mem_ofPred_eq, LSE.primeSupport, h5, h1]
  constructor
  · rintro ⟨hq, hd⟩
    exact ⟨hq, hq.dvd_mul.mpr ((hq.dvd_mul.mp hd).imp id hq.dvd_of_dvd_pow)⟩
  · rintro ⟨hq, hd⟩
    refine ⟨hq, hq.dvd_mul.mpr ((hq.dvd_mul.mp hd).imp id ?_)⟩
    intro hq5
    exact dvd_pow hq5 (by decide : 3 ≠ 0)

private theorem circle_three_halves_fifth :
    traceSupport (((3 : ℚ) / 2) ^ 2 - 2) 5 ≠ traceSupport (((3 : ℚ) / 2) ^ 2 - 2) 1 := by
  intro h
  have h5 : (11 : ℕ) ∈ traceSupport (((3 : ℚ) / 2) ^ 2 - 2) 5 := by
    exact ⟨by decide, by decide +kernel⟩
  have h1 : (11 : ℕ) ∉ traceSupport (((3 : ℚ) / 2) ^ 2 - 2) 1 := by
    intro hp
    have hn : ((2 - tracePolynomial (((3 : ℚ) / 2) ^ 2 - 2) 1) / 4).num.natAbs = 7 := by
      decide +kernel
    have hd := hp.2
    rw [hn] at hd
    exact (by decide : ¬ (11 : ℕ) ∣ 7) hd
  exact h1 (h ▸ h5)

/-- The only supported large odd-prime step in the circular sector is the fifth step at `u/v=1/2`. -/
theorem circle_traceSupport_largePrime_iff {u v m : ℕ}
    (hu : 0 < u) (huv : u < 2 * v) (hv : 2 ≤ v) (hcop : u.Coprime v)
    (hp : (2 * m + 1).Prime) (hp5 : 5 ≤ 2 * m + 1) :
    traceSupport (((u : ℚ) / v) ^ 2 - 2) (2 * m + 1) =
      traceSupport (((u : ℚ) / v) ^ 2 - 2) 1 ↔
      u = 1 ∧ v = 2 ∧ 2 * m + 1 = 5 := by
  constructor
  · intro hS
    obtain ⟨rfl, rfl⟩ := circle_largePrime_candidates hv hp5
      (circle_traceSupport_largePrime_bound huv hcop hp hp5 hS)
    have hu' : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu' with rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact False.elim ((by decide : ¬ Nat.Coprime 2 2) hcop)
    · exact False.elim (circle_three_halves_fifth hS)
  · rintro ⟨rfl, rfl, hm⟩
    rw [hm]
    exact circle_one_half_fifth

end LSE
