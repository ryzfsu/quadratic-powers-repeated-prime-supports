/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddLehmer
public import LSE.Arithmetic.GreatestCommonDivisor
public import LSE.Arithmetic.Descent
public import LSE.Real.PositiveNorm

@[expose] public section

set_option warningAsError true

namespace LSE

open Polynomial

private theorem tracePolynomial_twice_chebyshev (r : ℚ) (n : ℕ) :
    tracePolynomial (2 * r) n = 2 * (Chebyshev.T ℚ (n : ℤ)).eval r := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tracePolynomial, Chebyshev.T_zero]
  | one => norm_num [tracePolynomial, Chebyshev.T_one]
  | more n h0 h1 =>
    simp only [tracePolynomial, h0, h1, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Chebyshev.T_add_two, eval_sub, eval_mul, eval_X, eval_ofNat]
    ring

/-- The trace recurrence and Chebyshev evaluation give the same support at every index. -/
theorem invariantSupport_eq_traceSupport (A B : ℤ) (j : ℕ) :
    invariantSupport A B j = traceSupport ((A : ℚ) / (B : ℚ) - 2) j := by
  have h : (A : ℚ) / (B : ℚ) - 2 = 2 * ((A : ℚ) / (2 * (B : ℚ)) - 1) := by
    rw [mul_comm (2 : ℚ) (B : ℚ), div_mul_eq_div_div]
    ring
  have hd : invariantDiscriminant A B j =
      (2 - tracePolynomial ((A : ℚ) / (B : ℚ) - 2) j) / 4 := by
    rw [h, tracePolynomial_twice_chebyshev, invariantDiscriminant]
    ring
  rw [invariantSupport, traceSupport, hd]

/-- Positive real Lehmer factors grow faster than their odd index. -/
theorem positiveReal_oddLehmer_gt_index {A B : ℤ} (hB : 1 ≤ B) (hA : 4 * B < A)
    {m : ℕ} (hm : 0 < m) :
    (2 : ℤ) * (m : ℤ) + 1 < oddLehmer A B m := by
  have hs (n : ℕ) :
      3 * (n : ℤ) + 1 ≤ oddLehmer A B n ∧
      3 ≤ oddLehmer A B (n + 1) - B * oddLehmer A B n := by
    induction n with
    | zero =>
      norm_num [oddLehmer]
      omega
    | succ n hn =>
      have hn0 : 0 ≤ oddLehmer A B n := by omega
      have hBn := mul_nonneg (sub_nonneg.mpr hB) hn0
      constructor
      · push_cast
        linarith [hn.1, hn.2, hBn]
      · have hnext : 0 ≤ oddLehmer A B (n + 1) := by linarith [hn.2, hBn]
        have hAB := mul_nonneg (sub_nonneg.mpr hA.le) hnext
        have hD := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤
          oddLehmer A B (n + 1) - B * oddLehmer A B n by linarith [hn.2])
        change 3 ≤ oddLehmer A B (n + 2) - B * oddLehmer A B (n + 1)
        rw [oddLehmer]
        linarith [hn.2, hAB, hD]
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  linarith [(hs m).1]

private theorem positiveReal_support_one_ne_largePrime {A B p : ℕ}
    (hB : 0 < B) (hA : 4 * B < A) (hAB : A.Coprime B) (hp : p.Prime) (hp5 : 5 ≤ p) :
    invariantSupport A B 1 ≠ invariantSupport A B p := by
  intro h
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  have hm : 0 < m := by omega
  rw [invariantSupport_eq_traceSupport, invariantSupport_eq_traceSupport] at h
  have hB' : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  have hB'' : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hA' : (4 : ℤ) * B < A := by exact_mod_cast hA
  have hw := oddLehmer_natAbs_of_traceSupport_eq hB'
    (by simpa only [Int.natAbs_natCast] using hAB) m hp hp5 h.symm
  have hstrict := positiveReal_oddLehmer_gt_index hB'' hA' hm
  have hpos : 0 ≤ oddLehmer (A : ℤ) (B : ℤ) m := by omega
  have hh : (2 : ℕ) * m + 1 < (oddLehmer (A : ℤ) (B : ℤ) m).natAbs := by
    have hc : ((oddLehmer (A : ℤ) (B : ℤ) m).natAbs : ℤ) =
        oddLehmer (A : ℤ) (B : ℤ) m := Int.natAbs_of_nonneg hpos
    exact_mod_cast (show (2 : ℤ) * (m : ℤ) + 1 <
      ((oddLehmer (A : ℤ) (B : ℤ) m).natAbs : ℤ) by rwa [hc])
  omega

/-- A prime step of size at least five introduces a prime at every positive source index. -/
theorem positiveReal_support_ne_largePrime {A B j p : ℕ} (hB : 0 < B)
    (hA : 4 * B < A) (hj : 0 < j) (hp : p.Prime) (hp5 : 5 ≤ p) :
    invariantSupport A B j ≠ invariantSupport A B (p * j) := by
  obtain ⟨a, b, hb, ha, hab, hreindex⟩ := positiveReal_power_reindex hB hA hj
  have hbase := hreindex 1
  rw [one_mul] at hbase
  rw [hbase, hreindex p]
  exact positiveReal_support_one_ne_largePrime hb ha hab hp hp5

/-- A positive real orbit with square norm gains a prime at every prime step. -/
theorem positiveReal_square_support_ne_prime_step {u v j p : ℕ}
    (hv : 0 < v) (hu : 2 * v < u) (hj : 0 < j) (hp : p.Prime) :
    invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) j ≠
      invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) (p * j) := by
  have hA : 4 * v ^ 2 < u ^ 2 := by
    nlinarith [Nat.mul_lt_mul_of_pos_right hu (show 0 < u by omega),
      Nat.mul_lt_mul_of_pos_left hu (show 0 < 2 * v by omega)]
  by_cases h5 : 5 ≤ p
  · exact positiveReal_support_ne_largePrime (pow_pos hv 2) hA hj hp h5
  · have hp23 : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      interval_cases p <;> norm_num at hp <;> decide
    rcases hp23 with rfl | rfl
    · exact positiveReal_support_ne_double (pow_pos hv 2) hA hj
    · exact positiveReal_square_support_ne_triple hv hu hj

/-- For positive square norm in the real sector, inclusion of supports is equivalent
to divisibility of positive indices. -/
theorem positiveReal_square_support_subset_iff {u v i j : ℕ} (hv : 0 < v)
    (hu : 2 * v < u) (hj : 0 < j) :
    invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) j ⊆
      invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) i ↔ j ∣ i := by
  let S := invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ)
  let x := (((u ^ 2 : ℕ) : ℤ) : ℚ) / (((v ^ 2 : ℕ) : ℤ) : ℚ) - 2
  have hS (k : ℕ) : S k = traceSupport x k := invariantSupport_eq_traceSupport _ _ _
  have hmono (a b : ℕ) (_ha : 0 < a) (hab : a ∣ b) : S a ⊆ S b := by
    rw [hS, hS]
    exact traceSupport_mono x hab
  refine ⟨?_, hmono _ _ hj⟩
  intro hsub
  let g := j.gcd i
  have hg : 0 < g := Nat.gcd_pos_of_pos_left i hj
  have hgj : g ∣ j := Nat.gcd_dvd_left j i
  obtain ⟨k, hk⟩ := hgj
  have hEq : S g = S j := by
    rw [hS, hS, show g = j.gcd i by rfl, traceSupport_gcd, ← hS, ← hS]
    exact Set.inter_eq_left.mpr hsub
  rw [hk] at hEq
  have hk1 : k = 1 := by
    by_contra! h
    have hk0 : 0 < k := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hk
      exact hj.ne' hk
    obtain ⟨t, p, hp, ht, _, _, heq⟩ :=
      support_last_prime_step hmono hg (show 1 < k by omega) hEq
    have hne := positiveReal_square_support_ne_prime_step hv hu (Nat.mul_pos hg ht) hp
    exact hne (by simpa only [mul_comm p (g * t)] using heq)
  rw [hk, hk1, mul_one]
  exact Nat.gcd_dvd_right j i

/-- Positive square rational norm and positive discriminant give the same support poset
on the rational trace and norm of a quadratic orbit. -/
theorem positiveReal_square_orbitSupport_subset_iff {t w : ℚ} (hw : 0 < w)
    (hreal : 4 * w ^ 2 < t ^ 2) {i j : ℕ} (hj : 0 < j) :
    orbitSupport t (w ^ 2) j ⊆ orbitSupport t (w ^ 2) i ↔ j ∣ i := by
  have htw : 2 * w < |t| := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right h (abs_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * w by positivity)
    nlinarith [sq_abs t]
  let q := |t| / w
  have hq : 2 < q := (lt_div_iff₀ hw).mpr htw
  obtain ⟨u, v, hv, _, huv⟩ := fraction_of_positive_rat q (by linarith)
  have hvq : 0 < (v : ℚ) := by exact_mod_cast hv
  have hu : 2 * v < u := by
    have h : 2 < (u : ℚ) / (v : ℚ) := huv.symm ▸ hq
    exact_mod_cast (lt_div_iff₀ hvq).mp h
  have hsq : (u : ℚ) ^ 2 / (v : ℚ) ^ 2 = t ^ 2 / w ^ 2 := by
    rw [← div_pow, huv]
    change (|t| / w) ^ 2 = t ^ 2 / w ^ 2
    rw [div_pow, sq_abs]
  have hS (k : ℕ) : invariantSupport (u ^ 2 : ℕ) (v ^ 2 : ℕ) k =
      orbitSupport t (w ^ 2) k := by
    rw [invariantSupport_eq_traceSupport]
    push_cast
    rw [hsq]
    rfl
  rw [← hS j, ← hS i]
  exact positiveReal_square_support_subset_iff hv hu hj

/-- With positive square rational norm and positive discriminant the reduced numerator
supports of the quadratic orbit are pairwise distinct at positive indices. -/
theorem positiveReal_square_orbitSupport_eq_iff {t w : ℚ} (hw : 0 < w)
    (hreal : 4 * w ^ 2 < t ^ 2) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    orbitSupport t (w ^ 2) i = orbitSupport t (w ^ 2) j ↔ i = j := by
  constructor
  · intro h
    exact Nat.dvd_antisymm
      ((positiveReal_square_orbitSupport_subset_iff hw hreal hi).mp h.le)
      ((positiveReal_square_orbitSupport_subset_iff hw hreal hj).mp h.ge)
  · rintro rfl
    rfl

end LSE
