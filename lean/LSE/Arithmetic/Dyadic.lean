/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.TraceSupport

@[expose] public section

set_option warningAsError true

namespace LSE

/-- The first occurrence of the prime two at an odd denominator. -/
def dyadicResidueRank (x : ZMod 8) : ℕ :=
  match x.val with
  | 0 => 4
  | 1 => 6
  | 2 => 1
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 2
  | _ => 3

private theorem dyadic_period_start :
    ∀ x : ZMod 8, tracePolynomial x 24 = 2 ∧ tracePolynomial x 25 = x := by
  decide

private theorem dyadic_table :
    ∀ (x : ZMod 8) (j : Fin 24), tracePolynomial x j.val = 2 ↔ dyadicResidueRank x ∣ j.val := by
  decide

private theorem dyadicRank_dvd_period : ∀ x : ZMod 8, dyadicResidueRank x ∣ 24 := by
  decide

private theorem tracePolynomial_dyadic_period (x : ZMod 8) (j : ℕ) :
    tracePolynomial x (j + 24) = tracePolynomial x j := by
  induction j using Nat.twoStepInduction with
  | zero => exact (dyadic_period_start x).1
  | one => exact (dyadic_period_start x).2
  | more j ih₀ ih₁ =>
    calc
      tracePolynomial x (j + 2 + 24) =
          x * tracePolynomial x (j + 1 + 24) - tracePolynomial x (j + 24) := by
        rw [show j + 2 + 24 = j + 24 + 2 by omega,
          show j + 1 + 24 = j + 24 + 1 by omega]
        rfl
      _ = x * tracePolynomial x (j + 1) - tracePolynomial x j := by rw [ih₀, ih₁]
      _ = tracePolynomial x (j + 2) := rfl

theorem tracePolynomial_dyadic_rank (x : ZMod 8) (j : ℕ) :
    tracePolynomial x j = 2 ↔ dyadicResidueRank x ∣ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 24
    · exact dyadic_table x ⟨j, hj⟩
    · have hsplit : j - 24 + 24 = j := by omega
      have hprev : j - 24 < j := by omega
      conv_lhs => rw [← hsplit, tracePolynomial_dyadic_period]
      conv_rhs => rw [← hsplit]
      rw [ih _ hprev, Nat.dvd_add_iff_left (dyadicRank_dvd_period x)]

/-- The homogeneous form of the trace recurrence. -/
def scaledTracePolynomial {R : Type*} [CommRing R] (a b : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | j + 2 => a * scaledTracePolynomial a b (j + 1) - b ^ 2 * scaledTracePolynomial a b j

theorem scaledTracePolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R) (j : ℕ) :
    f (scaledTracePolynomial a b j) = scaledTracePolynomial (f a) (f b) j := by
  induction j using Nat.twoStepInduction with
  | zero => simpa only [scaledTracePolynomial, Nat.cast_ofNat] using (map_natCast f 2)
  | one => simp [scaledTracePolynomial]
  | more j ih₀ ih₁ => simp only [scaledTracePolynomial, map_sub, map_mul, map_pow, ih₀, ih₁]

theorem scaledTracePolynomial_eq_mul {R : Type*} [CommRing R] (a b x : R)
    (h : b * x = a) (j : ℕ) :
    scaledTracePolynomial a b j = b ^ j * tracePolynomial x j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [scaledTracePolynomial, tracePolynomial]
  | one => simpa [scaledTracePolynomial, tracePolynomial] using h.symm
  | more j ih₀ ih₁ =>
    rw [scaledTracePolynomial, tracePolynomial, ih₀, ih₁, ← h]
    simp only [pow_succ]
    ring

theorem coprime_eight_of_odd {b : ℕ} (h : ¬ 2 ∣ b) : b.Coprime 8 :=
  ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 3).symm

private theorem two_dvd_num_iff_eight_dvd (q : ℚ) (r : ℤ) (b : ℕ)
    (hb : ¬ 2 ∣ b) (hq : q = (r : ℚ) / (4 * (b : ℚ))) :
    2 ∣ q.num.natAbs ↔ (8 : ℤ) ∣ r := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero 2)
  have hbq : (4 * (b : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hb0)
  have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcrossq : (r : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (4 * (b : ℚ)) :=
    (div_eq_div_iff hbq hqden).mp (hq.symm.trans q.num_div_den.symm)
  have hcross : r * (q.den : ℤ) = q.num * (4 * (b : ℤ)) := by exact_mod_cast hcrossq
  constructor
  · intro hnum
    have hden : ¬ 2 ∣ q.den := fun hh =>
      (by decide : ¬ (2 : ℕ) ∣ 1) (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum hh)
    have hrmul : (8 : ℤ) ∣ r * (q.den : ℤ) := by
      obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr hnum
      refine ⟨k * (b : ℤ), ?_⟩
      rw [hcross, hk]
      ring
    have hrmulNat : 8 ∣ r.natAbs * q.den := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using (Int.natCast_dvd.mp hrmul)
    exact Int.natCast_dvd.mpr
      ((coprime_eight_of_odd hden).symm.dvd_of_dvd_mul_right hrmulNat)
  · rintro ⟨k, hk⟩
    have hcancel : (2 : ℤ) * k * (q.den : ℤ) = q.num * (b : ℤ) := by
      rw [hk] at hcross
      nlinarith only [hcross]
    have hproduct : (2 : ℤ) ∣ q.num * (b : ℤ) :=
      ⟨k * (q.den : ℤ), by rw [← hcancel]; ring⟩
    have hproductNat : 2 ∣ q.num.natAbs * b := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using (Int.natCast_dvd.mp hproduct)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hb).dvd_of_dvd_mul_right hproductNat

/-- The residue of a rational trace with odd denominator modulo eight. -/
def dyadicTraceResidue (x : ℚ) (h : ¬ 2 ∣ x.den) : ZMod 8 :=
  (x.num : ZMod 8) * ↑((ZMod.unitOfCoprime x.den (coprime_eight_of_odd h))⁻¹)

theorem traceSupport_two_iff (x : ℚ) (j : ℕ) (h : ¬ 2 ∣ x.den) :
    2 ∈ traceSupport x j ↔ dyadicResidueRank (dyadicTraceResidue x h) ∣ j := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hax : (x.den : ℚ) * x = x.num := by rw [mul_comm]; exact x.mul_den_eq_num
  let r : ℤ := 2 * (x.den : ℤ) ^ j - scaledTracePolynomial x.num (x.den : ℤ) j
  have hscaled := scaledTracePolynomial_map (Int.castRingHom ℚ) x.num (x.den : ℤ) j
  change ((scaledTracePolynomial x.num (x.den : ℤ) j : ℤ) : ℚ) =
    scaledTracePolynomial (x.num : ℚ) ((x.den : ℤ) : ℚ) j at hscaled
  push_cast at hscaled
  have hnr : (r : ℚ) = (x.den : ℚ) ^ j * (2 - tracePolynomial x j) := by
    dsimp only [r]
    push_cast
    rw [hscaled, scaledTracePolynomial_eq_mul _ _ _ hax j]
    ring
  have hfrac : (2 - tracePolynomial x j) / 4 = (r : ℚ) / (4 * ((x.den ^ j : ℕ) : ℚ)) := by
    rw [hnr]
    push_cast
    field_simp
  change (Nat.Prime 2 ∧ 2 ∣ ((2 - tracePolynomial x j) / 4).num.natAbs) ↔ _
  have hmod : (r : ZMod 8) = 0 ↔ (8 : ℤ) ∣ r := ZMod.intCast_zmod_eq_zero_iff_dvd r 8
  rw [and_iff_right Nat.prime_two,
    two_dvd_num_iff_eight_dvd _ _ _ (Nat.prime_two.coprime_iff_not_dvd.mp
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_right j)) hfrac,
    ← hmod, ← tracePolynomial_dyadic_rank]
  let b : (ZMod 8)ˣ := ZMod.unitOfCoprime x.den (coprime_eight_of_odd h)
  have hb : (↑b : ZMod 8) = x.den := ZMod.coe_unitOfCoprime _ _
  have hunit : IsUnit ((x.den : ZMod 8) ^ j) := (show IsUnit (x.den : ZMod 8) from ⟨b, hb⟩).pow j
  have hbx : (x.den : ZMod 8) * dyadicTraceResidue x h = (x.num : ZMod 8) := by
    change (x.den : ZMod 8) * ((x.num : ZMod 8) * ↑(b⁻¹)) = _
    rw [← hb, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hscaled8 := scaledTracePolynomial_map (Int.castRingHom (ZMod 8)) x.num (x.den : ℤ) j
  change ((scaledTracePolynomial x.num (x.den : ℤ) j : ℤ) : ZMod 8) =
    scaledTracePolynomial (x.num : ZMod 8) ((x.den : ℤ) : ZMod 8) j at hscaled8
  push_cast at hscaled8
  have hnr8 : (r : ZMod 8) =
      (x.den : ZMod 8) ^ j * (2 - tracePolynomial (dyadicTraceResidue x h) j) := by
    dsimp only [r]
    push_cast
    rw [hscaled8, scaledTracePolynomial_eq_mul _ _ _ hbx j]
    ring
  rw [hnr8]
  constructor
  · intro hr
    exact (sub_eq_zero.mp (hunit.mul_left_cancel (hr.trans (mul_zero _).symm))).symm
  · intro hr
    rw [hr, sub_self, mul_zero]

end LSE
