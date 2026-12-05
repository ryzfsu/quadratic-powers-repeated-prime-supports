/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.RationalSupport

@[expose] public section

set_option warningAsError true

namespace LSE

/-- At trace one, the negative square-norm invariant is `-(u/v)^2`. -/
def negativeSquareSupport (u v : ℕ) (j : ℕ) : Set ℕ :=
  supportAt (-((v : ℚ) ^ 2) / (u : ℚ) ^ 2) j

/-- The homogeneous trace numerator for trace `u/v` and norm minus one. -/
def negativeTraceNumerator (u v : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => u
  | n + 2 => u * negativeTraceNumerator u v (n + 1) + v ^ 2 * negativeTraceNumerator u v n

/-- The homogeneous difference quotient with roots of sum `u` and product `-v²`. -/
def negativeDifferenceQuotient (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => u * negativeDifferenceQuotient u v (n + 1) +
      v ^ 2 * negativeDifferenceQuotient u v n

theorem negativeDifferenceQuotient_fib_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (n : ℕ) : n.fib ≤ negativeDifferenceQuotient u v n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n hn hn' =>
      rw [Nat.fib_add_two, negativeDifferenceQuotient]
      have hu' := Nat.le_mul_of_pos_left (negativeDifferenceQuotient u v (n + 1)) hu
      have hv' := Nat.le_mul_of_pos_left (negativeDifferenceQuotient u v n) (pow_pos hv 2)
      omega

private theorem index_lt_fib {n : ℕ} (hn : 7 ≤ n) : n < n.fib := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n hn₀ hn₁ =>
      by_cases hn' : 7 ≤ n
      · have h₀ := hn₀ hn'
        have h₁ := hn₁ (by omega)
        rw [Nat.fib_add_two]
        omega
      · have : n = 5 ∨ n = 6 := by omega
        rcases this with rfl | rfl <;> decide

theorem negativeDifferenceQuotient_gt_index {u v n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hn : 7 ≤ n) : n < negativeDifferenceQuotient u v n :=
  (index_lt_fib hn).trans_le (negativeDifferenceQuotient_fib_le hu hv n)

theorem negativeDifferenceQuotient_five (u v : ℕ) :
    negativeDifferenceQuotient u v 5 = u ^ 4 + 3 * u ^ 2 * v ^ 2 + v ^ 4 := by
  simp only [negativeDifferenceQuotient]
  ring

theorem negativeDifferenceQuotient_five_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    negativeDifferenceQuotient u v 5 = 5 ↔ u = 1 ∧ v = 1 := by
  rw [negativeDifferenceQuotient_five]
  constructor
  · intro h
    have hU : 1 ≤ u ^ 4 := one_le_pow₀ (by omega : 1 ≤ u)
    have hV : 1 ≤ v ^ 4 := one_le_pow₀ (by omega : 1 ≤ v)
    have hUV : 0 < u ^ 2 * v ^ 2 := by positivity
    have hU' : u ^ 4 < 2 ^ 4 := by omega
    have hV' : v ^ 4 < 2 ^ 4 := by omega
    have hu2 : u < 2 := (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp hU'
    have hv2 : v < 2 := (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp hV'
    omega
  · rintro ⟨rfl, rfl⟩
    decide

private theorem three_not_dvd_sum_squares {u v : ℕ} (hc : u.Coprime v) :
    ¬ 3 ∣ u ^ 2 + v ^ 2 := by
  intro h
  have hmod := Nat.dvd_iff_mod_eq_zero.mp h
  rw [Nat.add_mod, Nat.pow_mod u 2 3, Nat.pow_mod v 2 3] at hmod
  have hu : u % 3 < 3 := Nat.mod_lt _ (by decide)
  have hv : v % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hu' : u % 3 <;> interval_cases hv' : v % 3 <;> norm_num at hmod
  have hu3 := Nat.dvd_iff_mod_eq_zero.mpr hu'
  have hv3 := Nat.dvd_iff_mod_eq_zero.mpr hv'
  have hg := Nat.dvd_gcd hu3 hv3
  rw [hc.gcd_eq_one] at hg
  omega

/-- The negative square-norm cubic test leaves exactly the golden-ratio source. -/
theorem negativeSquare_cubic_test {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) :
    (∃ e : ℕ, u ^ 2 + v ^ 2 = 3 ^ e ∨ u ^ 2 + v ^ 2 = 2 * 3 ^ e) ↔
      u = 1 ∧ v = 1 := by
  constructor
  · rintro ⟨e, he⟩
    have he0 : e = 0 := by
      cases e with
      | zero => rfl
      | succ k =>
          exfalso
          apply three_not_dvd_sum_squares hc
          have h3 : 3 ∣ (3 : ℕ) ^ (k + 1) := by
            rw [pow_succ]
            exact dvd_mul_left _ _
          rcases he with hh | hh
          · exact hh.symm ▸ h3
          · exact hh.symm ▸ dvd_mul_of_dvd_right h3 2
    subst e
    simp only [pow_zero, mul_one] at he
    have hU : u ≤ u ^ 2 := by nlinarith
    have hV : v ≤ v ^ 2 := by nlinarith
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, Or.inr (by decide)⟩

theorem negativeTraceNumerator_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    0 < negativeTraceNumerator u v n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [negativeTraceNumerator]
  | one => exact hu
  | more n hn hn' =>
      rw [negativeTraceNumerator]
      positivity

theorem negativeTraceNumerator_strictMono_from_one {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    StrictMono (fun n => negativeTraceNumerator u v (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change negativeTraceNumerator u v (n + 1) < negativeTraceNumerator u v (n + 2)
  rw [negativeTraceNumerator]
  have hleft := Nat.le_mul_of_pos_left (negativeTraceNumerator u v (n + 1)) hu
  have hright := mul_pos (pow_pos hv 2) (negativeTraceNumerator_pos hu hv n)
  omega

theorem negativeTraceNumerator_ge_four {u v g : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hg : 3 ≤ g) : 4 ≤ negativeTraceNumerator u v g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show g ≠ 0 by omega)
  have hmono := (negativeTraceNumerator_strictMono_from_one hu hv).monotone (show 2 ≤ n by omega)
  refine le_trans ?_ hmono
  simp only [negativeTraceNumerator]
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ (by omega : 1 ≤ u)
  have huv : 0 < u * v ^ 2 := by positivity
  nlinarith

theorem negativeTraceNumerator_mod_succ (u v j : ℕ) :
    negativeTraceNumerator u v (j + 1) % v = u ^ (j + 1) % v := by
  induction j with
  | zero => simp [negativeTraceNumerator]
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega, negativeTraceNumerator,
        show u ^ (n + 2) = u * u ^ (n + 1) by rw [pow_succ']]
      have hv : v ^ 2 * negativeTraceNumerator u v n % v = 0 := by
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self v (by decide)) _)
      rw [Nat.add_mod, hv, add_zero, Nat.mod_mod]
      rw [Nat.mul_mod u (negativeTraceNumerator u v (n + 1)), ih, ← Nat.mul_mod]

theorem negativeTraceNumerator_coprime {u v g : ℕ} (hc : u.Coprime v) (hg : 0 < g) :
    (negativeTraceNumerator u v g).Coprime (v ^ g) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  apply Nat.Coprime.pow_right
  have hpow : (u ^ (n + 1)).Coprime v := hc.pow_left (n + 1)
  unfold Nat.Coprime at hpow ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, negativeTraceNumerator_mod_succ, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hpow

theorem negativeTraceNumerator_even_gt {u v g : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hg : 0 < g) (he : Even g) :
    2 * v ^ g < negativeTraceNumerator u v g := by
  have hstep (k : ℕ) :
      2 * v ^ k ≤ negativeTraceNumerator u v k →
        2 * v ^ (k + 2) < negativeTraceNumerator u v (k + 2) := by
    intro hk
    rw [negativeTraceNumerator, pow_add]
    have hmul := Nat.mul_le_mul_left (v ^ 2) hk
    have hpos := mul_pos hu (negativeTraceNumerator_pos hu hv (k + 1))
    rw [mul_comm (v ^ 2) (2 * v ^ k), mul_assoc] at hmul
    omega
  have hweak (k : ℕ) : 2 * v ^ (k + k) ≤ negativeTraceNumerator u v (k + k) := by
    induction k with
    | zero => simp [negativeTraceNumerator]
    | succ k hk =>
      rw [show k + 1 + (k + 1) = (k + k) + 2 by omega]
      exact (hstep (k + k) hk).le
  obtain ⟨k, rfl⟩ := he
  cases k with
  | zero => omega
  | succ k =>
    rw [show k.succ + k.succ = (k + k) + 2 by omega]
    exact hstep (k + k) (hweak k)

/-- The integer tests at a prime step on a primitive negative square-norm source. -/
def negativeSquarePrimeCriterion (u v p : ℕ) : Prop :=
  (p = 2 ∧ (u = 1 ∨ u = 2)) ∨
  (p = 3 ∧ ∃ e : ℕ, u ^ 2 + v ^ 2 = 3 ^ e ∨ u ^ 2 + v ^ 2 = 2 * 3 ^ e) ∨
  (5 ≤ p ∧ (negativeDifferenceQuotient u v p = 1 ∨ negativeDifferenceQuotient u v p = p))

theorem negativeSquarePrimeCriterion_iff {u v p : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hp : p.Prime) :
    negativeSquarePrimeCriterion u v p ↔
      (p = 2 ∧ (u = 1 ∨ u = 2)) ∨ ((p = 3 ∨ p = 5) ∧ u = 1 ∧ v = 1) := by
  unfold negativeSquarePrimeCriterion
  rw [negativeSquare_cubic_test hu hv hc]
  constructor
  · rintro (h | ⟨h3, hgold⟩ | ⟨h5, hquot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h3, hgold⟩
    · have hcases : p = 5 ∨ 7 ≤ p := by
        by_cases h : p = 6
        · subst p
          exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
        · omega
      rcases hcases with rfl | hp7
      · have hge : 5 ≤ negativeDifferenceQuotient u v 5 := by
          have h := negativeDifferenceQuotient_fib_le hu hv 5
          exact h
        have heq : negativeDifferenceQuotient u v 5 = 5 := hquot.resolve_left (by omega)
        exact Or.inr ⟨Or.inr rfl, (negativeDifferenceQuotient_five_eq hu hv).mp heq⟩
      · have hlt := negativeDifferenceQuotient_gt_index hu hv hp7
        omega
  · rintro (h | ⟨rfl | rfl, hgold⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, hgold⟩)
    · exact Or.inr (Or.inr ⟨le_rfl, Or.inr ((negativeDifferenceQuotient_five_eq hu hv).mpr hgold)⟩)

/-- The trace-one recurrence rescales the same homogeneous trace at every index. -/
theorem negativeTraceNumerator_traceOne {u : ℕ} (hu : 0 < u) (v j : ℕ) :
    tracePower (-((v : ℚ) ^ 2) / (u : ℚ) ^ 2) j =
      (negativeTraceNumerator u v j : ℚ) / (u : ℚ) ^ j := by
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  induction j using Nat.twoStepInduction with
  | zero => norm_num [tracePower, negativeTraceNumerator]
  | one => simp [tracePower, negativeTraceNumerator, huq]
  | more n h₀ h₁ =>
      rw [tracePower, negativeTraceNumerator, h₀, h₁]
      push_cast
      rw [pow_succ', pow_succ']
      field_simp
      ring

/-- Undo trace-one rescaling to obtain the discriminant of the norm-minus-one pair. -/
theorem negativeSquare_discriminant {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (j : ℕ) :
    discriminantAt (-((v : ℚ) ^ 2) / (u : ℚ) ^ 2) j =
      1 - ((negativeTraceNumerator u v j : ℚ) / (v : ℚ) ^ j) ^ 2 /
        (4 * (-1 : ℚ) ^ j) := by
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [discriminantAt, negativeTraceNumerator_traceOne hu, div_pow, neg_pow, div_pow]
  field_simp
  ring

/-- The four specified indices of the golden-ratio orbit have support `{5}`. -/
theorem goldenRatio_support (j : ℕ) (hj : j ∈ ({1, 2, 3, 5} : Finset ℕ)) :
    negativeSquareSupport 1 1 j = {5} := by
  have hn : (discriminantAt (-1) j).num.natAbs = (5 : ℕ) ∨
      (discriminantAt (-1) j).num.natAbs = (5 : ℕ) ^ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  ext p
  simp only [negativeSquareSupport, Nat.cast_one, one_pow, div_one,
    supportAt, Set.mem_ofPred_eq, primeSupport, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hd⟩
    have h5 : p ∣ (5 : ℕ) := by
      rcases hn with hn | hn
      · rwa [hn] at hd
      · rw [hn] at hd
        exact hp.dvd_of_dvd_pow hd
    exact (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd p h5 |>.resolve_left hp.ne_one
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rcases hn with hn | hn
    · rw [hn]
    · rw [hn]
      decide

/-- Assemble the exact negative square-norm collision list from the support gcd law,
the even-source exclusion, and the odd-source prime-step identities. -/
theorem negativeSquare_collisions_of_prime_steps {u v i j : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) (hi : 0 < i) (hij : i < j)
    (gcd_support : ∀ a b : ℕ, 0 < a → 0 < b →
      negativeSquareSupport u v (a.gcd b) =
        negativeSquareSupport u v a ∩ negativeSquareSupport u v b)
    (even_step : ∀ g p : ℕ, 0 < g → Even g → p.Prime →
      negativeSquareSupport u v g ≠ negativeSquareSupport u v (g * p))
    (odd_step : ∀ g p : ℕ, Odd g → p.Prime →
      (negativeSquareSupport u v g = negativeSquareSupport u v (g * p) ↔
        negativeSquarePrimeCriterion (negativeTraceNumerator u v g) (v ^ g) p)) :
    negativeSquareSupport u v i = negativeSquareSupport u v j ↔
      (i = 1 ∧ j = 2 ∧ (u = 1 ∨ u = 2)) ∨
        (u = 1 ∧ v = 1 ∧ i ∈ ({1, 2, 3, 5} : Finset ℕ) ∧
          j ∈ ({1, 2, 3, 5} : Finset ℕ)) := by
  let S := negativeSquareSupport u v
  have hmono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) : S a ⊆ S b := by
    have h := gcd_support a b ha hb
    rw [Nat.gcd_eq_left hab] at h
    intro q hq
    have hmem : q ∈ S a ∩ S b := h ▸ hq
    exact hmem.2
  have hbetween {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (hab : a ∣ b) (hbc : b ∣ c) (h : S a = S c) : S a = S b := by
    exact Set.Subset.antisymm (hmono ha hb hab) (h ▸ hmono hb hc hbc)
  have hprime {g p : ℕ} (hg : 0 < g) (hp : p.Prime) (h : S g = S (g * p)) :
      g = 1 := by
    rcases Nat.even_or_odd g with he | ho
    · exact False.elim (even_step g p hg he hp h)
    · by_contra hg1
      have hg3 : 3 ≤ g := by obtain ⟨k, hk⟩ := ho; omega
      have hfour := negativeTraceNumerator_ge_four hu hv hg3
      have htest := (odd_step g p ho hp).mp h
      have hcases := (negativeSquarePrimeCriterion_iff (negativeTraceNumerator_pos hu hv g)
        (pow_pos hv g) (negativeTraceNumerator_coprime hc hg) hp).mp htest
      rcases hcases with ⟨_, hsmall | hsmall⟩ | ⟨_, hsmall, _⟩ <;> omega
  have hproper {a b : ℕ} (ha : 0 < a) (hab : a ∣ b) (hlt : a < b)
      (h : S a = S b) : a = 1 := by
    obtain ⟨k, hk⟩ := hab
    have hk1 : k ≠ 1 := by rintro rfl; simp at hk; omega
    obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd hk1
    have hdiv : a * p ∣ b := ⟨q, by rw [hk, hq, mul_assoc]⟩
    exact hprime ha hp (hbetween ha (mul_pos ha hp.pos) (by omega)
      (dvd_mul_right a p) hdiv h)
  have hclass {a : ℕ} (ha : 1 < a) (h : S 1 = S a) :
      (a = 2 ∧ (u = 1 ∨ u = 2)) ∨ ((a = 3 ∨ a = 5) ∧ u = 1 ∧ v = 1) := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    have hpa : S 1 = S p := hbetween (by decide) hp.pos (by omega) (one_dvd p) hpd h
    have hp_eq : p = a := by
      by_contra hne
      have hlt : p < a := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpd) hne
      have hp1 := hproper hp.pos hpd hlt (hpa.symm.trans h)
      exact hp.ne_one hp1
    subst p
    have htest := (odd_step 1 a (by decide) hp).mp (by simpa only [one_mul] using h)
    simp only [negativeTraceNumerator, pow_one] at htest
    exact (negativeSquarePrimeCriterion_iff hu hv hc hp).mp htest
  constructor
  · intro h
    have hj : 0 < j := by omega
    let g := i.gcd j
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left j hi
    have hgi : g ∣ i := Nat.gcd_dvd_left i j
    have hgj : g ∣ j := Nat.gcd_dvd_right i j
    have hgle : g ≤ i := Nat.le_of_dvd hi hgi
    have hglt : g < j := lt_of_le_of_lt hgle hij
    have hgjS : S g = S j := by
      change negativeSquareSupport u v (i.gcd j) = negativeSquareSupport u v j
      rw [gcd_support i j hi hj, h, Set.inter_self]
    have hg1 := hproper hgpos hgj hglt hgjS
    rw [hg1] at hgjS
    have hj1 : 1 < j := by omega
    rcases hclass hj1 hgjS with ⟨rfl, hu12⟩ | ⟨hj35, hu1, hv1⟩
    · exact Or.inl ⟨by omega, rfl, hu12⟩
    · have hji : S 1 = S i := hgjS.trans h.symm
      have hiMember : i ∈ ({1, 2, 3, 5} : Finset ℕ) := by
        by_cases hi1 : i = 1
        · simpa only [hi1] using (by decide : (1 : ℕ) ∈ ({1, 2, 3, 5} : Finset ℕ))
        · rcases hclass (by omega) hji with ⟨rfl, _⟩ | ⟨rfl | rfl, _, _⟩ <;> decide
      have hjMember : j ∈ ({1, 2, 3, 5} : Finset ℕ) := by
        rcases hj35 with rfl | rfl <;> decide
      exact Or.inr ⟨hu1, hv1, hiMember, hjMember⟩
  · rintro (⟨rfl, rfl, hu12⟩ | ⟨rfl, rfl, hiGold, hjGold⟩)
    · have htest := (negativeSquarePrimeCriterion_iff (p := 2) hu hv hc (by decide)).mpr
        (Or.inl ⟨rfl, hu12⟩)
      exact (odd_step 1 2 (by decide) (by decide)).mpr (by simpa only [negativeTraceNumerator, pow_one] using htest)
    · exact (goldenRatio_support i hiGold).trans (goldenRatio_support j hjGold).symm

end LSE
