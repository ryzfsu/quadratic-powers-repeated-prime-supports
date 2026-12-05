/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.ChebyshevCoordinates

@[expose] public section

set_option warningAsError true

namespace LSE

open Polynomial

/-- The normalized discriminant at an index for the reduced invariant A/B. -/
noncomputable def invariantDiscriminant (A B : ℤ) (j : ℕ) : ℚ :=
  (1 - (Chebyshev.T ℚ (j : ℤ)).eval ((A : ℚ) / (2 * (B : ℚ)) - 1)) / 2

/-- The prime support of the reduced normalized discriminant. -/
def invariantSupport (A B : ℤ) (j : ℕ) : Set ℕ :=
  {p | primeSupport (invariantDiscriminant A B j) p}

theorem invariantDiscriminant_pair {R : Type*} [Field R] [Algebra ℚ R]
    (A B : ℤ) (hB : B ≠ 0) (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : algebraMap ℚ R ((A : ℚ) / (B : ℚ)) = (a + b) ^ 2 / (a * b)) (j : ℕ) :
    algebraMap ℚ R (invariantDiscriminant A B j) =
      1 - (a ^ j + b ^ j) ^ 2 / (4 * (a ^ j * b ^ j)) := by
  let r := (A : ℚ) / (2 * (B : ℚ)) - 1
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hr : 2 * r = (A : ℚ) / (B : ℚ) - 2 := by
    dsimp [r]
    field_simp
  have htrace : a / b + b / a = algebraMap ℚ R (2 * r) := by
    rw [hr, map_sub, h]
    simp only [map_ofNat]
    field_simp
    ring
  have hnorm : a / b * (b / a) = 1 := by field_simp
  have ht := normOne_powerTrace r (a / b) (b / a) htrace hnorm j
  rw [map_mul, map_ofNat, div_pow, div_pow] at ht
  unfold invariantDiscriminant
  change algebraMap ℚ R ((1 - (Chebyshev.T ℚ (j : ℤ)).eval r) / 2) = _
  simp only [map_div₀, map_sub, map_one, map_ofNat]
  have haj : a ^ j ≠ 0 := pow_ne_zero j ha
  have hbj : b ^ j ≠ 0 := pow_ne_zero j hb
  have h2 : (2 : R) ≠ 0 := by
    intro hzero
    have hz : algebraMap ℚ R 2 = algebraMap ℚ R 0 := by simpa using hzero
    have hq := (algebraMap ℚ R).injective hz
    norm_num at hq
  have h4 : (4 : R) ≠ 0 := by
    rw [show (4 : R) = 2 ^ 2 by ring]
    exact pow_ne_zero _ h2
  field_simp [h2, h4] at ht ⊢
  linear_combination -2 * ht

theorem invariantDiscriminant_one (A B : ℤ) (hB : B ≠ 0) :
    invariantDiscriminant A B 1 = (4 * (B : ℚ) - (A : ℚ)) / (4 * (B : ℚ)) := by
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  norm_num [invariantDiscriminant, Chebyshev.T_one]
  field_simp
  ring

theorem invariantDiscriminant_two (A B : ℤ) (hB : B ≠ 0) :
    invariantDiscriminant A B 2 =
      (4 * (B : ℚ) - (A : ℚ)) * (A : ℚ) / (4 * (B : ℚ) ^ 2) := by
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  norm_num [invariantDiscriminant, Chebyshev.T_two, eval_sub, eval_mul, eval_pow]
  field_simp
  ring

theorem invariantDiscriminant_three (A B : ℤ) (hB : B ≠ 0) :
    invariantDiscriminant A B 3 =
      (4 * (B : ℚ) - (A : ℚ)) * ((A : ℚ) - (B : ℚ)) ^ 2 / (4 * (B : ℚ) ^ 3) := by
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hT : Chebyshev.T ℚ 3 = 4 * X ^ 3 - 3 * X := by
    rw [show (3 : ℤ) = 1 + 2 by decide, Chebyshev.T_add_two]
    norm_num [Chebyshev.T_two, Chebyshev.T_one]
    ring
  norm_num [invariantDiscriminant, hT, eval_sub, eval_mul, eval_pow]
  field_simp
  ring

private theorem coprime_sub_multiple {a b : ℕ} (k : ℕ) (ha : k * b ≤ a)
    (hab : a.Coprime b) : (a - k * b).Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one] at hab ⊢
  let d := (a - k * b).gcd b
  have hdB : d ∣ b := Nat.gcd_dvd_right _ _
  have hdA : d ∣ a := by
    convert dvd_add (Nat.gcd_dvd_left (a - k * b) b) (dvd_mul_of_dvd_right hdB k) using 1
    omega
  exact Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hdA hdB)

/-- For a numerator coprime to the odd-denominator part, reduction can remove
only powers of two. The prime two survives exactly when eight divides the numerator. -/
theorem primeSupport_quarter_fraction {n d p : ℕ} (hd : 0 < d) (hc : n.Coprime d) :
    primeSupport (-(n : ℚ) / (4 * (d : ℚ))) p ↔
      p.Prime ∧ (if p = 2 then 8 ∣ n else p ∣ n) := by
  let q := (n : ℚ) / (4 * (d : ℚ))
  have hq : q = Rat.divInt (n : ℤ) (4 * (d : ℤ)) := by
    simp [q, Rat.divInt_eq_div]
  have hd' : (4 * (d : ℤ)) ≠ 0 := by positivity
  obtain ⟨c, hcn, hcd⟩ := Rat.num_den_mk hd' hq
  have hcn' : n = c.natAbs * q.num.natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hcn
  have hcd' : 4 * d = c.natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hcd
  have hcd4 : c.natAbs ∣ 4 := by
    have hn : c.natAbs ∣ n := ⟨q.num.natAbs, hcn'⟩
    have hprod : c.natAbs ∣ 4 * d := ⟨q.den, hcd'⟩
    exact (hc.of_dvd_left hn).dvd_of_dvd_mul_right hprod
  rw [neg_div]
  change primeSupport (-q) p ↔ _
  simp only [primeSupport, Rat.num_neg_eq_neg_num, Int.natAbs_neg]
  refine and_congr_right fun hp ↦ ?_
  by_cases hp2 : p = 2
  · subst p
    change 2 ∣ q.num.natAbs ↔ 8 ∣ n
    constructor
    · intro hnum
      have hdodd : ¬ 2 ∣ q.den := by
        intro hden
        have h2 : 2 ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd hnum hden
        have hcop := q.reduced
        change q.num.natAbs.gcd q.den = 1 at hcop
        omega
      have hden2 : (2 : ℕ).Coprime q.den := by
        by_contra h
        exact hdodd ((show Nat.Prime 2 by decide).dvd_iff_not_coprime.mpr h)
      have hden4 : (4 : ℕ).Coprime q.den := hden2.pow_left 2
      have hc4 : 4 ∣ c.natAbs := hden4.dvd_of_dvd_mul_right (hcd' ▸ dvd_mul_right 4 d)
      rw [hcn', ← Nat.dvd_antisymm hc4 hcd4]
      convert Nat.mul_dvd_mul_left 4 hnum using 1
    · intro hn
      have hmul := Nat.mul_dvd_mul_right hcd4 (q.num.natAbs)
      have h8 : 8 ∣ 4 * q.num.natAbs := dvd_trans (hcn' ▸ hn) hmul
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h8
  · simp only [ite_eq_right hp2]
    constructor
    · intro h
      rw [hcn']
      exact dvd_mul_of_dvd_right h _
    · intro h
      rw [hcn'] at h
      refine (hp.dvd_mul.mp h).resolve_left ?_
      intro hpc
      have hp4 := dvd_trans hpc hcd4
      have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
      exact hp2 ((show Nat.Prime 2 by decide).eq_one_or_self_of_dvd p hp2' |>.resolve_left hp.ne_one)

private theorem positive_formulas {A B : ℕ} (hB : 0 < B) (hA : 4 * B < A) :
    let J := A - 4 * B
    invariantDiscriminant A B 1 = -(J : ℚ) / (4 * (B : ℚ)) ∧
    invariantDiscriminant A B 2 = -((J * A : ℕ) : ℚ) / (4 * (B : ℚ) ^ 2) ∧
    invariantDiscriminant A B 3 = -((J * (A - B) ^ 2 : ℕ) : ℚ) / (4 * (B : ℚ) ^ 3) := by
  have hB' : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  have hJ : ((A - 4 * B : ℕ) : ℚ) = (A : ℚ) - 4 * (B : ℚ) := by
    rw [Nat.cast_sub hA.le]; push_cast; ring
  have hAB : ((A - B : ℕ) : ℚ) = (A : ℚ) - (B : ℚ) :=
    Nat.cast_sub (by omega)
  rw [invariantDiscriminant_one _ _ hB', invariantDiscriminant_two _ _ hB',
    invariantDiscriminant_three _ _ hB']
  push_cast
  rw [hJ, hAB]
  exact ⟨by ring, by ring, by ring⟩

/-- Explicit support at indices one, two and three in the positive real sector. -/
theorem positiveReal_support_small {A B p : ℕ} (hB : 0 < B) (hA : 4 * B < A)
    (hAB : A.Coprime B) :
    let J := A - 4 * B
    (p ∈ invariantSupport A B 1 ↔ p.Prime ∧ (if p = 2 then 8 ∣ J else p ∣ J)) ∧
    (p ∈ invariantSupport A B 2 ↔ p.Prime ∧ (if p = 2 then 8 ∣ J * A else p ∣ J * A)) ∧
    (p ∈ invariantSupport A B 3 ↔ p.Prime ∧
      (if p = 2 then 8 ∣ J * (A - B) ^ 2 else p ∣ J * (A - B) ^ 2)) := by
  simp only [invariantSupport, Set.mem_ofPred_eq]
  obtain ⟨h1, h2, h3⟩ := positive_formulas hB hA
  have hJ := coprime_sub_multiple 4 hA.le hAB
  have hD : (A - B).Coprime B := (Nat.coprime_sub_self_left (by omega)).mpr hAB
  rw [h1, h2, h3]
  exact ⟨primeSupport_quarter_fraction hB hJ,
    by exact_mod_cast primeSupport_quarter_fraction (p := p) (pow_pos hB 2) ((hJ.mul_left hAB).pow_right 2),
    by simpa only [Nat.cast_pow] using (primeSupport_quarter_fraction (p := p) (pow_pos hB 3)
      ((hJ.mul_left (hD.pow_left 2)).pow_right 3))⟩

/-- Doubling always introduces a prime in the positive real sector. -/
theorem positiveReal_support_one_ne_two {A B : ℕ} (hB : 0 < B) (hA : 4 * B < A)
    (hAB : A.Coprime B) : invariantSupport A B 1 ≠ invariantSupport A B 2 := by
  intro heq
  let J := A - 4 * B
  have hJ : 0 < J := by omega
  have hsum : J + 4 * B = A := by omega
  have hprime {p : ℕ} (hp : p.Prime) (hpA : p ∣ A) : p = 2 := by
    by_contra hp2
    obtain ⟨h1, h2, _⟩ := positiveReal_support_small (p := p) hB hA hAB
    have hm2 : p ∈ invariantSupport A B 2 :=
      h2.mpr ⟨hp, by simpa only [ite_eq_right hp2] using dvd_mul_of_dvd_right hpA J⟩
    have hpJ : p ∣ J := by
      have hm1 := (h1.mp (heq ▸ hm2)).2
      simpa only [ite_eq_right hp2] using hm1
    have hp4B : p ∣ 4 * B := by
      have hd := Nat.dvd_sub hpA hpJ
      rwa [← hsum, Nat.add_sub_cancel_left] at hd
    rcases hp.dvd_mul.mp hp4B with hp4 | hpB
    · have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 2 from hp4)
      exact hp2 ((show Nat.Prime 2 by decide).eq_one_or_self_of_dvd p hp2' |>.resolve_left hp.ne_one)
    · have hh : p ∣ A.gcd B := Nat.dvd_gcd hpA hpB
      change A.gcd B = 1 at hAB
      exact hp.not_dvd_one (hAB ▸ hh)
  obtain ⟨e, he⟩ : ∃ e : ℕ, A = 2 ^ e :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) hprime⟩
  have he3 : 3 ≤ e := by
    by_contra! he3
    interval_cases e <;> norm_num at he <;> omega
  have h8A : 8 ∣ A := he ▸ Nat.pow_dvd_pow 2 he3
  have hBodd : ¬ 2 ∣ B := by
    intro h2B
    have h2A := dvd_trans (by decide : 2 ∣ 8) h8A
    have hh := Nat.dvd_gcd h2A h2B
    change A.gcd B = 1 at hAB
    omega
  have hnot8J : ¬ 8 ∣ J := by
    intro h8J
    have h8B : 8 ∣ 4 * B := by
      have hmul := Nat.dvd_sub h8A h8J
      rwa [← hsum, Nat.add_sub_cancel_left] at hmul
    exact hBodd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h8B)
  obtain ⟨h1, h2, _⟩ := positiveReal_support_small (p := 2) hB hA hAB
  have hm2 : 2 ∈ invariantSupport A B 2 :=
    h2.mpr ⟨by decide, dvd_mul_of_dvd_right h8A J⟩
  exact hnot8J (h1.mp (heq ▸ hm2)).2

private theorem eight_dvd_tripling_numerator {A B : ℕ} (hA : 4 * B < A)
    (hAB : A.Coprime B) :
    let J := A - 4 * B
    8 ∣ J * (A - B) ^ 2 ↔ 8 ∣ J ∨ 4 ∣ A - B := by
  let J := A - 4 * B
  let y := A - B
  change 8 ∣ J * y ^ 2 ↔ 8 ∣ J ∨ 4 ∣ y
  have hy : J + 3 * B = y := by omega
  have hcop := (Nat.coprime_sub_self_left (show B ≤ A by omega)).mpr hAB
  change y.Coprime B at hcop
  by_cases hye : 2 ∣ y
  · have hJo : ¬ 2 ∣ J := by
      intro hJ
      have h : 2 ∣ 3 * B := by
        have hd := Nat.dvd_sub hye hJ
        rwa [← hy, Nat.add_sub_cancel_left] at hd
      have hB : 2 ∣ B := ((show Nat.Prime 2 by decide).dvd_mul.mp h).resolve_left (by decide)
      have hh := Nat.dvd_gcd hye hB
      change y.gcd B = 1 at hcop
      omega
    have hJ8 : (8 : ℕ).Coprime J := by
      have hJ2 : (2 : ℕ).Coprime J := by
        by_contra h
        exact hJo ((show Nat.Prime 2 by decide).dvd_iff_not_coprime.mpr h)
      exact hJ2.pow_left 3
    have hsquare : 8 ∣ y ^ 2 ↔ 4 ∣ y := by
      rw [pow_two]
      rcases hye with ⟨k, hk⟩
      rw [hk, show (2 * k) * (2 * k) = 4 * (k * k) by ring]
      constructor
      · intro h
        have h2 : 2 ∣ k * k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h
        have hk2 : 2 ∣ k := ((show Nat.Prime 2 by decide).dvd_mul.mp h2).elim id id
        exact Nat.mul_dvd_mul_left 2 hk2
      · intro h
        have hk2 : 2 ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
        exact Nat.mul_dvd_mul_left 4 (dvd_mul_of_dvd_left hk2 k)
    constructor
    · intro h
      exact Or.inr (hsquare.mp (hJ8.dvd_of_dvd_mul_left h))
    · intro h
      rcases h with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (hsquare.mpr h) _
  · have hy8 : (8 : ℕ).Coprime (y ^ 2) := by
      have hy2 : (2 : ℕ).Coprime y := by
        by_contra h
        exact hye ((show Nat.Prime 2 by decide).dvd_iff_not_coprime.mpr h)
      exact (hy2.pow_left 3).pow_right 2
    constructor
    · intro h
      exact Or.inl (hy8.dvd_of_dvd_mul_right h)
    · intro h
      rcases h with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact (hye (dvd_trans (by decide : 2 ∣ 4) h)).elim

private theorem only_three_of_odd_common {A B p : ℕ} (hA : 4 * B < A)
    (hAB : A.Coprime B) (hp : p.Prime) (hpJ : p ∣ A - 4 * B) (hpy : p ∣ A - B) :
    p = 3 := by
  have hthreeB : p ∣ 3 * B := by
    have hdiff := Nat.dvd_sub hpy hpJ
    convert hdiff using 1
    omega
  rcases hp.dvd_mul.mp hthreeB with hp3 | hpB
  · exact (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p hp3 |>.resolve_left hp.ne_one
  · have hcop := (Nat.coprime_sub_self_left (show B ≤ A by omega)).mpr hAB
    have hh := Nat.dvd_gcd hpy hpB
    change (A - B).gcd B = 1 at hcop
    exact (hp.not_dvd_one (hcop ▸ hh)).elim

private theorem three_dvd_discriminant_gap {A B : ℕ} (hA : 4 * B < A)
    (h : 3 ∣ A - B) : 3 ∣ A - 4 * B := by
  have h' := Nat.dvd_sub h (dvd_mul_right 3 B)
  convert h' using 1
  omega

theorem three_power_or_twice {y : ℕ} (hy : y ≠ 0) (h4 : ¬ 4 ∣ y)
    (hprime : ∀ {p}, p.Prime → p ∣ y → p ≠ 2 → p = 3) :
    ∃ e : ℕ, y = 3 ^ e ∨ y = 2 * 3 ^ e := by
  by_cases h2 : 2 ∣ y
  · obtain ⟨k, hk⟩ := h2
    have hk2 : ¬ 2 ∣ k := by
      intro h
      exact h4 (hk ▸ Nat.mul_dvd_mul_left 2 h)
    have hk3 : k = 3 ^ k.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro p hp hpk
      apply hprime hp (hk ▸ dvd_mul_of_dvd_right hpk 2)
      intro h
      exact hk2 (h ▸ hpk)
    exact ⟨_, Or.inr (hk.trans (by rw [← hk3]))⟩
  · have hy3 : y = 3 ^ y.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hy
      intro p hp hpy
      apply hprime hp hpy
      intro h
      exact h2 (h ▸ hpy)
    exact ⟨_, Or.inl hy3⟩

/-- The exact tripling collision criterion in the positive real sector. -/
theorem positiveReal_support_one_eq_three_iff {A B : ℕ} (hB : 0 < B)
    (hA : 4 * B < A) (hAB : A.Coprime B) :
    invariantSupport A B 1 = invariantSupport A B 3 ↔
      ∃ e : ℕ, 0 < e ∧ (A - B = 3 ^ e ∨ A - B = 2 * 3 ^ e) := by
  let J := A - 4 * B
  let y := A - B
  have hy : J + 3 * B = y := by omega
  change invariantSupport A B 1 = invariantSupport A B 3 ↔
    ∃ e : ℕ, 0 < e ∧ (y = 3 ^ e ∨ y = 2 * 3 ^ e)
  have h8 := eight_dvd_tripling_numerator hA hAB
  change 8 ∣ J * y ^ 2 ↔ 8 ∣ J ∨ 4 ∣ y at h8
  constructor
  · intro heq
    have h4 : ¬ 4 ∣ y := by
      intro h4
      obtain ⟨h1, _, h3⟩ := positiveReal_support_small (p := 2) hB hA hAB
      have hm3 : 2 ∈ invariantSupport A B 3 := h3.mpr ⟨by decide, h8.mpr (Or.inr h4)⟩
      have hJ8 : 8 ∣ J := (h1.mp (heq ▸ hm3)).2
      have hJe : 2 ∣ J := dvd_trans (by decide : 2 ∣ 8) hJ8
      have hye : 2 ∣ y := dvd_trans (by decide : 2 ∣ 4) h4
      have hB : 2 ∣ B := by
        have h := Nat.dvd_sub hye hJe
        rw [← hy, Nat.add_sub_cancel_left] at h
        exact ((show Nat.Prime 2 by decide).dvd_mul.mp h).resolve_left (by decide)
      have hcop := (Nat.coprime_sub_self_left (show B ≤ A by omega)).mpr hAB
      have hh := Nat.dvd_gcd hye hB
      change y.gcd B = 1 at hcop
      omega
    have hprime {p : ℕ} (hp : p.Prime) (hpy : p ∣ y) (hp2 : p ≠ 2) : p = 3 := by
      obtain ⟨h1, _, h3⟩ := positiveReal_support_small (p := p) hB hA hAB
      have hm3 : p ∈ invariantSupport A B 3 := h3.mpr ⟨hp, by
        simp only [ite_eq_right hp2]
        exact dvd_mul_of_dvd_right (dvd_pow hpy (by decide : 2 ≠ 0)) J⟩
      have hpJ : p ∣ J := by simpa only [ite_eq_right hp2] using (h1.mp (heq ▸ hm3)).2
      exact only_three_of_odd_common hA hAB hp hpJ hpy
    obtain ⟨e, he⟩ := three_power_or_twice (show y ≠ 0 by omega) h4 hprime
    refine ⟨e, ?_, he⟩
    by_contra! he0
    have he0' : e = 0 := by omega
    rcases he with he | he <;> rw [he0', pow_zero] at he <;> omega
  · rintro ⟨e, he, hy3 | hy3⟩
    all_goals
      have h3y : 3 ∣ y := by
        have hd : (3 : ℕ) ∣ 3 ^ e := dvd_pow_self _ he.ne'
        rw [hy3]
        first | exact hd | exact dvd_mul_of_dvd_right hd 2
      have h3J : 3 ∣ J := three_dvd_discriminant_gap hA h3y
      have h4y : ¬ 4 ∣ y := by
        have hodd : (2 : ℕ).Coprime (3 ^ e) := (by decide : Nat.Coprime 2 3).pow_right e
        have hn : ¬ (2 : ℕ) ∣ 3 ^ e :=
          fun hd ↦ (show Nat.Prime 2 by decide).dvd_iff_not_coprime.mp hd hodd
        intro h
        rw [hy3] at h
        first
        | exact hn (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
        | exact hn (dvd_trans (by decide : 2 ∣ 4) h)
      ext p
      obtain ⟨h1, _, h3⟩ := positiveReal_support_small (p := p) hB hA hAB
      rw [h1, h3]
      refine and_congr_right fun hp ↦ ?_
      by_cases hp2 : p = 2
      · subst p
        change 8 ∣ J ↔ 8 ∣ J * y ^ 2
        rw [h8, or_iff_left h4y]
      · simp only [ite_eq_right hp2]
        constructor
        · exact fun h ↦ dvd_mul_of_dvd_left h _
        · intro h
          rcases hp.dvd_mul.mp h with hd | hd
          · exact hd
          · have hpy : p ∣ y := hp.dvd_of_dvd_pow hd
            rw [hy3] at hpy
            have hp3p : p ∣ 3 ^ e := by
              first
              | exact hpy
              | exact (hp.dvd_mul.mp hpy).resolve_left (by
                  intro hd2
                  exact hp2 ((show Nat.Prime 2 by decide).eq_one_or_self_of_dvd p hd2 |>.resolve_left hp.ne_one))
            exact dvd_trans (hp.dvd_of_dvd_pow hp3p) h3J

/-- A real orbit with a positive square norm has no tripling collision at its first index. -/
theorem positiveReal_square_support_one_ne_three {u v : ℕ} (hv : 0 < v) (hu : 2 * v < u)
    (huv : u.Coprime v) :
    invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) 1 ≠
      invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) 3 := by
  have hA : 4 * v ^ 2 < u ^ 2 := by
    nlinarith [Nat.mul_lt_mul_of_pos_right hu (show 0 < u by omega),
      Nat.mul_lt_mul_of_pos_left hu (show 0 < 2 * v by omega)]
  intro h
  obtain ⟨e, he, heq | heq⟩ :=
    (positiveReal_support_one_eq_three_iff (pow_pos hv 2) hA (huv.pow 2 2)).mp h
  · have hfactor : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by
      have hsum : u = (u - v) + v := by omega
      nth_rw 1 [hsum]
      have hh : ((u - v + v) ^ 2) = (u - v) * (u + v) + v ^ 2 := by
        conv_rhs => rw [hsum]
        rw [Nat.add_sub_cancel]
        ring
      omega
    have hu' : u - v ≠ 1 := by omega
    have hv' : u + v ≠ 1 := by omega
    have hp_dvd {k : ℕ} (hk : k ∣ (3 : ℕ) ^ e) (hk1 : k ≠ 1) : 3 ∣ k := by
      obtain ⟨p, hp, hpdk⟩ := Nat.exists_prime_and_dvd hk1
      have hp3 := hp.dvd_of_dvd_pow (dvd_trans hpdk hk)
      have heq : p = 3 :=
        (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p hp3 |>.resolve_left hp.ne_one
      exact heq ▸ hpdk
    rw [hfactor] at heq
    have h3l := hp_dvd (heq ▸ dvd_mul_right (u - v) (u + v)) hu'
    have h3r := hp_dvd (heq ▸ dvd_mul_left (u + v) (u - v)) hv'
    have h3v : 3 ∣ v := by
      have hh : 3 ∣ 2 * v := by
        convert Nat.dvd_sub h3r h3l using 1
        omega
      exact ((show Nat.Prime 3 by decide).dvd_mul.mp hh).resolve_left (by decide)
    have h3u : 3 ∣ u := by
      convert dvd_add h3l h3v using 1
      omega
    have hh := Nat.dvd_gcd h3u h3v
    change u.gcd v = 1 at huv
    norm_num [huv] at hh
  · have hodd : (2 : ℕ).Coprime (3 ^ e) := (by decide : Nat.Coprime 2 3).pow_right e
    have hn : ¬ (2 : ℕ) ∣ 3 ^ e :=
      fun hd ↦ (show Nat.Prime 2 by decide).dvd_iff_not_coprime.mp hd hodd
    have hmod : 2 * 3 ^ e % 4 = 2 := by omega
    have hsq (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod]
      have hh : x % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize hx : x % 4 = r at hh ⊢
      interval_cases r <;> decide
    have hsum : u ^ 2 = v ^ 2 + 2 * 3 ^ e := by omega
    have h := congrArg (fun n : ℕ ↦ n % 4) hsum
    rw [Nat.add_mod, hmod] at h
    rcases hsq u with hU | hU <;> rcases hsq v with hV | hV <;> simp_all

private noncomputable abbrev chebyshevAt (r : ℚ) (j : ℕ) : ℚ :=
  (Chebyshev.T ℚ (j : ℤ)).eval r

private theorem chebyshevAt_mul (r : ℚ) (i j : ℕ) :
    chebyshevAt r (i * j) = chebyshevAt (chebyshevAt r j) i := by
  simp only [chebyshevAt, Nat.cast_mul, Chebyshev.T_mul, eval_comp]

private theorem chebyshevAt_two (r : ℚ) : chebyshevAt r 2 = 2 * r ^ 2 - 1 := by
  norm_num [chebyshevAt, Chebyshev.T_two, eval_pow, eval_sub, eval_mul]

private theorem chebyshevAt_gt_one {r : ℚ} (hr : 1 < r) {j : ℕ} (hj : 0 < j) :
    1 < chebyshevAt r j := by
  have hrec (n : ℕ) : chebyshevAt r (n + 2) =
      2 * r * chebyshevAt r (n + 1) - chebyshevAt r n := by
    simp only [chebyshevAt, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Chebyshev.T_add_two, eval_sub, eval_mul, eval_X, eval_ofNat]
  have hstep (n : ℕ) : 1 ≤ chebyshevAt r n ∧ chebyshevAt r n < chebyshevAt r (n + 1) := by
    induction n with
    | zero =>
      norm_num [chebyshevAt, Chebyshev.T_zero, Chebyshev.T_one, hr]
    | succ n ih =>
      have hpos : 0 ≤ chebyshevAt r (n + 1) := by linarith [ih.1, ih.2]
      have hmul := mul_nonneg (sub_nonneg.mpr hr.le) hpos
      constructor
      · exact ih.1.trans ih.2.le
      · change chebyshevAt r (n + 1) < chebyshevAt r (n + 2)
        rw [hrec]
        nlinarith [ih.2]
  cases j with
  | zero => omega
  | succ j => exact (hstep j).1.trans_lt (hstep j).2

theorem fraction_of_positive_rat (q : ℚ) (hq : 0 < q) :
    ∃ u v : ℕ, 0 < v ∧ u.Coprime v ∧ (u : ℚ) / (v : ℚ) = q := by
  refine ⟨q.num.natAbs, q.den, q.den_pos, q.reduced, ?_⟩
  have hnum : 0 ≤ q.num := by
    by_contra! h
    have hneg : (q.num : ℚ) / (q.den : ℚ) < 0 :=
      div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h) (by exact_mod_cast q.den_pos)
    rw [Rat.num_div_den] at hneg
    exact (not_lt_of_ge hq.le) hneg
  have hcast : (q.num.natAbs : ℚ) = q.num := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : ℚ)) (Int.natAbs_of_nonneg hnum)
  rw [hcast, Rat.num_div_den]

private theorem invariantSupport_reindex {A B A' B' : ℤ} (j k : ℕ)
    (h : (A' : ℚ) / (2 * (B' : ℚ)) - 1 =
      chebyshevAt ((A : ℚ) / (2 * (B : ℚ)) - 1) j) :
    invariantSupport A B (k * j) = invariantSupport A' B' k := by
  have hd : invariantDiscriminant A B (k * j) = invariantDiscriminant A' B' k := by
    change (1 - chebyshevAt _ (k * j)) / 2 = (1 - chebyshevAt _ k) / 2
    rw [chebyshevAt_mul, h]
  unfold invariantSupport
  rw [hd]

/-- A positive-index power has a reduced positive real invariant, with exact reindexing
of the next support computation at every index. -/
theorem positiveReal_power_reindex {A B j : ℕ} (hB : 0 < B)
    (hA : 4 * B < A) (hj : 0 < j) :
    ∃ a b : ℕ, 0 < b ∧ 4 * b < a ∧ a.Coprime b ∧
      ∀ k, invariantSupport A B (k * j) = invariantSupport a b k := by
  let r := (A : ℚ) / (2 * (B : ℚ)) - 1
  have hBq : 0 < (B : ℚ) := by exact_mod_cast hB
  have hr : 1 < r := by
    dsimp [r]
    have hAq : 4 * (B : ℚ) < (A : ℚ) := by exact_mod_cast hA
    have h : 2 < (A : ℚ) / (2 * (B : ℚ)) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  let s := chebyshevAt r j
  have hs : 1 < s := chebyshevAt_gt_one hr hj
  obtain ⟨a, b, hb, hab, hq⟩ := fraction_of_positive_rat (2 * s + 2) (by linarith)
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  have ha : 4 * b < a := by
    have h : 4 < (a : ℚ) / (b : ℚ) := by rw [hq]; linarith
    exact_mod_cast (lt_div_iff₀ hbq).mp h
  have hkey : (a : ℚ) / (2 * (b : ℚ)) - 1 = s := by
    field_simp at hq ⊢
    linarith
  exact ⟨a, b, hb, ha, hab, fun k ↦ invariantSupport_reindex j k (by push_cast; exact hkey)⟩

/-- The positive real orbit has no doubling collision at any positive source index. -/
theorem positiveReal_support_ne_double {A B j : ℕ} (hB : 0 < B)
    (hA : 4 * B < A) (hj : 0 < j) :
    invariantSupport A B j ≠ invariantSupport A B (2 * j) := by
  obtain ⟨a, b, hb, ha, hab, h⟩ := positiveReal_power_reindex hB hA hj
  have h1 := h 1
  rw [one_mul] at h1
  rw [h1, h 2]
  exact positiveReal_support_one_ne_two hb ha hab

/-- The positive real orbit with square norm has no tripling collision at any positive source index. -/
theorem positiveReal_square_support_ne_triple {u v j : ℕ} (hv : 0 < v) (hu : 2 * v < u)
    (hj : 0 < j) :
    invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) j ≠
      invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) (3 * j) := by
  let r := (u : ℚ) / (2 * (v : ℚ))
  have hvq : 0 < (v : ℚ) := by exact_mod_cast hv
  have hr : 1 < r := by
    apply (lt_div_iff₀ (by positivity)).mpr
    norm_num
    exact_mod_cast hu
  let s := chebyshevAt r j
  have hs : 1 < s := chebyshevAt_gt_one hr hj
  obtain ⟨a, b, hb, hab, hq⟩ := fraction_of_positive_rat (2 * s) (by linarith)
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  have ha : 2 * b < a := by
    have h : 2 < (a : ℚ) / (b : ℚ) := by rw [hq]; linarith
    exact_mod_cast (lt_div_iff₀ hbq).mp h
  have hone : (u : ℚ) ^ 2 / (2 * (v : ℚ) ^ 2) - 1 = chebyshevAt r 2 := by
    rw [chebyshevAt_two]
    dsimp [r]
    field_simp
  have htwo : (a : ℚ) ^ 2 / (2 * (b : ℚ) ^ 2) - 1 = chebyshevAt s 2 := by
    rw [chebyshevAt_two]
    have h : (a : ℚ) ^ 2 / (2 * (b : ℚ) ^ 2) = ((a : ℚ) / (b : ℚ)) ^ 2 / 2 := by
      rw [div_pow]
      field_simp
    rw [h, hq]
    ring
  have hcomp : chebyshevAt (chebyshevAt r 2) j = chebyshevAt s 2 := by
    rw [← chebyshevAt_mul, mul_comm j 2, chebyshevAt_mul]
  have hkey : (a : ℚ) ^ 2 / (2 * (b : ℚ) ^ 2) - 1 =
      chebyshevAt ((u : ℚ) ^ 2 / (2 * (v : ℚ) ^ 2) - 1) j := by
    rw [hone, htwo, hcomp]
  have h1 := invariantSupport_reindex (A := (u ^ 2 : ℕ)) (B := (v ^ 2 : ℕ))
    (A' := (a ^ 2 : ℕ)) (B' := (b ^ 2 : ℕ)) j 1 (by push_cast; exact hkey)
  have h3 := invariantSupport_reindex (A := (u ^ 2 : ℕ)) (B := (v ^ 2 : ℕ))
    (A' := (a ^ 2 : ℕ)) (B' := (b ^ 2 : ℕ)) j 3 (by push_cast; exact hkey)
  rw [one_mul] at h1
  rw [h1, h3]
  exact positiveReal_square_support_one_ne_three hb ha hab

end LSE
