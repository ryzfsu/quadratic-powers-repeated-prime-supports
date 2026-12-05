/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Real.PrimeGrowth
public import LSE.Real.CubicPullback

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 4096

namespace LSE

/-- The divided difference of two homogeneous trace sequences with the same denominator. -/
def traceQuotient {R : Type*} [CommRing R] (x y b : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => x * traceQuotient x y b (n + 1) - b ^ 2 * traceQuotient x y b n +
      scaledTracePolynomial y b (n + 1)

theorem traceQuotient_identity {R : Type*} [CommRing R] (x y b : R) (n : ℕ) :
    (x - y) * traceQuotient x y b n = scaledTracePolynomial x b n - scaledTracePolynomial y b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [traceQuotient, scaledTracePolynomial]
  | one => simp [traceQuotient, scaledTracePolynomial]
  | more n h0 h1 =>
    rw [traceQuotient, scaledTracePolynomial, scaledTracePolynomial]
    linear_combination x * h1 - b ^ 2 * h0

private theorem traceQuotient_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y b : R) (n : ℕ) :
    f (traceQuotient x y b n) = traceQuotient (f x) (f y) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [traceQuotient]
  | one => simp [traceQuotient]
  | more n h0 h1 =>
    simp only [traceQuotient, map_add, map_sub, map_mul, map_pow,
      h0, h1, scaledTracePolynomial_map]

private theorem traceQuotient_mod_three_period (a b : ZMod 3) (n : ℕ) :
    scaledTracePolynomial (-b) b ((n + 2) + 36) = scaledTracePolynomial (-b) b (n + 2) ∧
      traceQuotient (a - 2 * b) (-b) b ((n + 2) + 36) =
        traceQuotient (a - 2 * b) (-b) b (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => fin_cases a <;> fin_cases b <;> decide +kernel
  | one => fin_cases a <;> fin_cases b <;> decide +kernel
  | more n h0 h1 =>
    have hidx : n + 2 + 2 + 36 = (n + 2 + 36) + 2 := by omega
    have hidx1 : n + 2 + 36 + 1 = (n + 1 + 2) + 36 := by omega
    rw [hidx]
    constructor
    · rw [scaledTracePolynomial, hidx1, h1.1, h0.1, scaledTracePolynomial]
      rfl
    · rw [traceQuotient, hidx1, h1.1, h1.2, h0.2, traceQuotient]
      rfl

private theorem traceQuotient_mod_three_ne_zero (a b : ZMod 3) (h : a ≠ 0 ∨ b ≠ 0)
    {n : ℕ} (hn : n % 6 = 1 ∨ n % 6 = 5) :
    traceQuotient (a - 2 * b) (-b) b n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 38
    · have hf : ∀ (a b : ZMod 3) (k : Fin 38),
          (a ≠ 0 ∨ b ≠ 0) → (k.val % 6 = 1 ∨ k.val % 6 = 5) →
            traceQuotient (a - 2 * b) (-b) b k.val ≠ 0 := by decide +kernel
      exact hf a b ⟨n, hs⟩ h hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = (k + 2) + 36 := ⟨n - 38, by omega⟩
      rw [(traceQuotient_mod_three_period a b k).2]
      exact ih _ (by omega) (by omega)

theorem traceQuotient_three_not_dvd {A B : ℤ} (h : ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B))
    {n : ℕ} (hn : n % 6 = 1 ∨ n % 6 = 5) :
    ¬ (3 : ℤ) ∣ traceQuotient (A - 2 * B) (-B) B n := by
  intro hd
  let f : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have hz : f (traceQuotient (A - 2 * B) (-B) B n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [traceQuotient_map, map_sub, map_mul, map_neg, map_ofNat] at hz
  apply traceQuotient_mod_three_ne_zero (f A) (f B) _ hn hz
  by_contra! hh
  exact h ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.2⟩

theorem tracePolynomial_neg_one (n : ℕ) (hn : n % 3 ≠ 0) :
    tracePolynomial (-1 : ℤ) n = -1 := by
  have hperiod (k : ℕ) : tracePolynomial (-1 : ℤ) (k + 3) = tracePolynomial (-1) k := by
    rw [show k + 3 = (k + 1) + 2 by omega, tracePolynomial, tracePolynomial]
    ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> norm_num at hn <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [hperiod]
      exact ih _ (by omega) (by omega)

private theorem scaledTracePolynomial_mono_positive {x b : ℤ} (hb : 1 ≤ b)
    (hx : 2 * b < x) :
    Monotone (scaledTracePolynomial x b) := by
  have h (n : ℕ) : 0 ≤ scaledTracePolynomial x b n ∧
      b * scaledTracePolynomial x b n ≤ scaledTracePolynomial x b (n + 1) := by
    induction n with
    | zero =>
      norm_num [scaledTracePolynomial]
      omega
    | succ n ih =>
      obtain ⟨hpos, hstep⟩ := ih
      have hpos' : 0 ≤ scaledTracePolynomial x b (n + 1) :=
        (mul_nonneg (by omega) hpos).trans hstep
      refine ⟨hpos', ?_⟩
      change b * scaledTracePolynomial x b (n + 1) ≤ scaledTracePolynomial x b (n + 2)
      rw [scaledTracePolynomial]
      have hm := mul_nonneg (show 0 ≤ x - 2 * b by omega) hpos'
      have hm' := mul_nonneg (show 0 ≤ b by omega) (sub_nonneg.mpr hstep)
      nlinarith
  apply monotone_nat_of_le_succ
  intro n
  exact ((by simpa using mul_le_mul_of_nonneg_right hb (h n).1) :
    scaledTracePolynomial x b n ≤ b * scaledTracePolynomial x b n).trans (h n).2

private theorem traceQuotient_gt_two {A B : ℤ} (hB : 0 < B) (hA : 4 * B < A)
    {n : ℕ} (hn : 2 < n) (hn3 : n % 3 ≠ 0) :
    2 < traceQuotient (A - 2 * B) (-B) B n := by
  let x := A - 2 * B
  have hx : 2 * B < x := by omega
  have hx1 : 2 * B + 1 ≤ x := by omega
  have hb : 1 ≤ B := by omega
  have hxpos : 0 ≤ x := by omega
  have hlower : 6 * x ≤ scaledTracePolynomial x B 3 := by
    have hh : (2 * B + 1) ^ 2 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ x + (2 * B + 1) by omega)]
    have hb2 : 1 ≤ B ^ 2 := by nlinarith
    have hdisc : 6 ≤ x ^ 2 - 3 * B ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hdisc hxpos
    norm_num [scaledTracePolynomial]
    nlinarith
  have hmono := scaledTracePolynomial_mono_positive hb hx (show 3 ≤ n by omega)
  have hP : scaledTracePolynomial (-B) B n = -(B ^ n) := by
    rw [scaledTracePolynomial_eq_mul (-B) B (-1) (by ring) n, tracePolynomial_neg_one n hn3]
    ring
  have hpow : 0 ≤ B ^ n := pow_nonneg (by omega) n
  have hQ := traceQuotient_identity x (-B) B n
  rw [hP] at hQ
  have hcoef : x - -B = A - B := by dsimp [x]; ring
  rw [hcoef] at hQ
  have hfac : 0 ≤ A - B := by omega
  change 2 < traceQuotient x (-B) B n
  by_contra! h
  have hupper := mul_le_mul_of_nonneg_left h hfac
  nlinarith

/-- A positive real orbit has no cubic factor of the collision form at an odd
source greater than one and coprime to three. -/
theorem no_cubicFactor_odd_positive_pullback {A B : ℤ} (hB : 0 < B) (hA : 4 * B < A)
    (h : ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B)) {n : ℕ} (hn : 1 < n)
    (hnmod : n % 6 = 1 ∨ n % 6 = 5) :
    ¬ cubicFactor (poweredNumerator A B n - B ^ n) := by
  have hn3 : n % 3 ≠ 0 := by omega
  let Q := traceQuotient (A - 2 * B) (-B) B n
  have hQ : 2 < Q := traceQuotient_gt_two hB hA (by omega) hn3
  have hQ3 : ¬ (3 : ℤ) ∣ Q := traceQuotient_three_not_dvd h hnmod
  have hfactor : poweredNumerator A B n - B ^ n = (A - B) * Q := by
    have hP : scaledTracePolynomial (-B) B n = -(B ^ n) := by
      rw [scaledTracePolynomial_eq_mul (-B) B (-1) (by ring) n, tracePolynomial_neg_one n hn3]
      ring
    have hf := traceQuotient_identity (A - 2 * B) (-B) B n
    rw [hP] at hf
    unfold poweredNumerator Q
    linear_combination -hf
  rintro ⟨e, he | he⟩
  · have hdiv : Q.natAbs ∣ 3 ^ e := by
      have hh : Q ∣ (3 : ℤ) ^ e := (hfactor ▸ he) ▸ dvd_mul_left Q (A - B)
      have := Int.natAbs_dvd_natAbs.mpr hh
      simpa using this
    have hcop : Q.natAbs.Coprime (3 ^ e) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hd ↦ hQ3 (Int.natCast_dvd.mpr hd))).pow_left e).symm
    have hh : Q.natAbs = 1 := hcop.eq_one_of_dvd hdiv
    omega
  · have hdiv : Q.natAbs ∣ 2 * 3 ^ e := by
      have hh : Q ∣ 2 * (3 : ℤ) ^ e := (hfactor ▸ he) ▸ dvd_mul_left Q (A - B)
      have hf := Int.natAbs_dvd_natAbs.mpr hh
      simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide,
        show (3 : ℤ).natAbs = 3 by decide] using hf
    have hcop : Q.natAbs.Coprime (3 ^ e) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hd ↦ hQ3 (Int.natCast_dvd.mpr hd))).pow_left e).symm
    have hh := Nat.le_of_dvd (by decide : 0 < 2) (hcop.dvd_of_dvd_mul_right hdiv)
    omega

private theorem not_both_three_dvd {A B : ℤ} (hc : IsCoprime A B) :
    ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B) := by
  rintro ⟨ha, hb⟩
  obtain ⟨x, y, h⟩ := hc
  have hthree : (3 : ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
  norm_num at hthree

/-- The cubic collision factor can occur only at the first positive source index. -/
theorem no_cubicFactor_positive_pullback {A B : ℤ} (hB : 0 < B) (hA : 4 * B < A)
    (hc : IsCoprime A B) {n : ℕ} (hn : 1 < n) :
    ¬ cubicFactor (poweredNumerator A B n - B ^ n) := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm : 0 < m := by omega
    rw [poweredNumerator_two_mul hB.ne', mul_comm 2 m, pow_mul]
    have hpos := poweredNumerator_real_positive hB hA hm
    have hbpow : 0 < B ^ m := pow_pos hB m
    exact no_cubicFactor_two_pullback (by linarith) hbpow.ne' hpos
      (not_both_three_dvd (poweredNumerator_coprime hc hm))
  · by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      have hm : 0 < m := by omega
      rw [poweredNumerator_three_mul hB.ne', mul_comm 3 m, pow_mul]
      have hpos := poweredNumerator_real_positive hB hA hm
      have hbpow : 0 < B ^ m := pow_pos hB m
      exact no_cubicFactor_three_pullback (by linarith) hbpow.ne' hpos
        (not_both_three_dvd (poweredNumerator_coprime hc hm))
    · exact no_cubicFactor_odd_positive_pullback hB hA (not_both_three_dvd hc) hn (by omega)

private theorem cubicFactor_nat {A B : ℕ} (hB : 0 < B) (hA : 4 * B < A) :
    cubicFactor ((A : ℤ) - (B : ℤ)) ↔
      ∃ e : ℕ, 0 < e ∧ (A - B = 3 ^ e ∨ A - B = 2 * 3 ^ e) := by
  have hsub : ((A - B : ℕ) : ℤ) = (A : ℤ) - (B : ℤ) := Nat.cast_sub (by omega)
  rw [← hsub]
  constructor
  · rintro ⟨e, he | he⟩
    all_goals
      have hpos : 0 < e := by
        by_contra! hz
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        omega
      refine ⟨e, hpos, ?_⟩
      first | exact Or.inl (by exact_mod_cast he) | exact Or.inr (by exact_mod_cast he)
  · rintro ⟨e, _, he | he⟩
    · exact ⟨e, Or.inl (by exact_mod_cast he)⟩
    · exact ⟨e, Or.inr (by exact_mod_cast he)⟩

/-- Every positive real source index greater than one has distinct support from its triple,
including all nonsquare positive norms. -/
theorem positiveReal_support_ne_triple_of_gt_one {A B n : ℕ} (hB : 0 < B) (hA : 4 * B < A)
    (hAB : A.Coprime B) (hn : 1 < n) :
    invariantSupport A B n ≠ invariantSupport A B (3 * n) := by
  have hn0 : 0 < n := by omega
  let a := poweredNumerator (A : ℤ) (B : ℤ) n
  let b := (B : ℤ) ^ n
  have hB' : 0 < (B : ℤ) := by exact_mod_cast hB
  have hA' : 4 * (B : ℤ) < (A : ℤ) := by exact_mod_cast hA
  have hb : 0 < b := pow_pos hB' n
  have ha : 4 * b < a := poweredNumerator_real_positive hB' hA' hn0
  have hab : IsCoprime (A : ℤ) (B : ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa only [Int.gcd, Int.natAbs_natCast] using hAB
  have hcop := Int.isCoprime_iff_gcd_eq_one.mp (poweredNumerator_coprime hab hn0)
  change a.natAbs.Coprime b.natAbs at hcop
  have hcasta : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
  have hcastb : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
  have hsmallB : 0 < b.natAbs := by omega
  have hsmallA : 4 * b.natAbs < a.natAbs := by omega
  intro h
  rw [invariantSupport_eq_traceSupport, invariantSupport_eq_traceSupport] at h
  have h1 := traceSupport_poweredNumerator hB'.ne' 1 n (a := (A : ℤ))
  rw [one_mul] at h1
  rw [h1, traceSupport_poweredNumerator hB'.ne' 3 n] at h
  have heq : invariantSupport a.natAbs b.natAbs 1 = invariantSupport a.natAbs b.natAbs 3 := by
    rw [invariantSupport_eq_traceSupport, invariantSupport_eq_traceSupport, hcasta, hcastb]
    simpa only [a, b, Int.cast_pow] using h
  have hf := (cubicFactor_nat hsmallB hsmallA).mpr
    ((positiveReal_support_one_eq_three_iff hsmallB hsmallA hcop).mp heq)
  rw [hcasta, hcastb] at hf
  exact no_cubicFactor_positive_pullback hB' hA' hab hn hf

/-- At positive source indices, the only prime step that can preserve support is
the step from one to three. -/
theorem positiveReal_support_prime_step_eq_iff {A B n p : ℕ} (hB : 0 < B)
    (hA : 4 * B < A) (hAB : A.Coprime B) (hn : 0 < n) (hp : p.Prime) :
    invariantSupport A B n = invariantSupport A B (p * n) ↔
      n = 1 ∧ p = 3 ∧ cubicFactor ((A : ℤ) - B) := by
  constructor
  · intro h
    have h5 : ¬ 5 ≤ p := fun hp5 ↦ positiveReal_support_ne_largePrime hB hA hn hp hp5 h
    have hp23 : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      interval_cases p <;> norm_num at hp <;> decide
    rcases hp23 with rfl | rfl
    · exact (positiveReal_support_ne_double hB hA hn h).elim
    · have hn1 : n = 1 := by
        by_contra hh
        exact positiveReal_support_ne_triple_of_gt_one hB hA hAB (by omega) h
      subst n
      rw [mul_one] at h
      exact ⟨rfl, rfl, (cubicFactor_nat hB hA).mpr
        ((positiveReal_support_one_eq_three_iff hB hA hAB).mp h)⟩
  · rintro ⟨rfl, rfl, hc⟩
    rw [mul_one, positiveReal_support_one_eq_three_iff hB hA hAB]
    exact (cubicFactor_nat hB hA).mp hc

/-- In the positive real sector, the only support inclusion outside index
divisibility comes from the exact collision of the first and third supports. -/
theorem positiveReal_support_subset_iff {A B i j : ℕ} (hB : 0 < B) (hA : 4 * B < A)
    (hAB : A.Coprime B) (hj : 0 < j) :
    invariantSupport A B j ⊆ invariantSupport A B i ↔
      j ∣ i ∨ (j = 3 ∧ cubicFactor ((A : ℤ) - B)) := by
  let S := invariantSupport A B
  let x := (((A : ℕ) : ℤ) : ℚ) / (((B : ℕ) : ℤ) : ℚ) - 2
  have hS (k : ℕ) : S k = traceSupport x k := invariantSupport_eq_traceSupport _ _ _
  have hmono (a b : ℕ) (_ha : 0 < a) (hab : a ∣ b) : S a ⊆ S b := by
    rw [hS, hS]
    exact traceSupport_mono x hab
  constructor
  · intro hsub
    by_cases hd : j ∣ i
    · exact Or.inl hd
    right
    let g := j.gcd i
    have hg : 0 < g := Nat.gcd_pos_of_pos_left i hj
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left j i
    change j = g * k at hk
    have hEq : S g = S j := by
      rw [hS, hS, show g = j.gcd i by rfl, traceSupport_gcd, ← hS, ← hS]
      exact Set.inter_eq_left.mpr hsub
    have hk0 : 0 < k := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hk
      exact hj.ne' hk
    have hk1 : 1 < k := by
      by_contra! hcontra
      have h : k = 1 := by omega
      rw [h, mul_one] at hk
      exact hd (hk.symm ▸ Nat.gcd_dvd_right j i)
    rw [hk] at hEq
    obtain ⟨t, p, hp, ht, hkt, _, heq⟩ := support_last_prime_step hmono hg hk1 hEq
    have hprime := (positiveReal_support_prime_step_eq_iff hB hA hAB (Nat.mul_pos hg ht) hp).mp
      (by simpa only [mul_comm p (g * t)] using heq)
    obtain ⟨hgt, hp3, hc⟩ := hprime
    refine ⟨?_, hc⟩
    calc
      j = g * (t * p) := by rw [← hkt, ← hk]
      _ = 3 := by rw [← mul_assoc, hgt, hp3, one_mul]
  · rintro (h | ⟨rfl, hc⟩)
    · exact hmono _ _ hj h
    · rw [← (positiveReal_support_one_eq_three_iff hB hA hAB).mpr ((cubicFactor_nat hB hA).mp hc)]
      exact hmono 1 i (by decide) (one_dvd i)

/-- The only distinct positive indices with equal support in the positive real sector
are one and three, when their exact cubic criterion holds. -/
theorem positiveReal_support_eq_iff {A B i j : ℕ} (hB : 0 < B) (hA : 4 * B < A)
    (hAB : A.Coprime B) (hi : 0 < i) (hj : 0 < j) :
    invariantSupport A B i = invariantSupport A B j ↔
      i = j ∨ (((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧ cubicFactor ((A : ℤ) - B)) := by
  constructor
  · intro h
    rcases (positiveReal_support_subset_iff hB hA hAB hi).mp h.le with hij | ⟨hi3, hc⟩
    · rcases (positiveReal_support_subset_iff hB hA hAB hj).mp h.ge with hji | ⟨hj3, hc⟩
      · exact Or.inl (Nat.dvd_antisymm hij hji)
      · subst j
        rcases (Nat.dvd_prime Nat.prime_three).mp hij with rfl | rfl
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hc⟩
        · exact Or.inl rfl
    · rcases (positiveReal_support_subset_iff hB hA hAB hj).mp h.ge with hji | ⟨hj3, _⟩
      · subst i
        rcases (Nat.dvd_prime Nat.prime_three).mp hji with rfl | rfl
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hc⟩
        · exact Or.inl rfl
      · exact Or.inl (hi3.trans hj3.symm)
  · rintro (rfl | ⟨h, hc⟩)
    · rfl
    · have h13 := (positiveReal_support_one_eq_three_iff hB hA hAB).mpr
        ((cubicFactor_nat hB hA).mp hc)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h13
      · exact h13.symm

end LSE
