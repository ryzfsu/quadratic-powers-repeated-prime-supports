/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddPrimes
public import LSE.Arithmetic.Dyadic

@[expose] public section

set_option warningAsError true

namespace LSE

/-- The numerator at index zero is zero, so every prime belongs to its support. -/
theorem traceSupport_zero (x : ℚ) (p : ℕ) :
    p ∈ traceSupport x 0 ↔ p.Prime := by
  simp [traceSupport, LSE.primeSupport, tracePolynomial]

/-- Every prime has a divisibility rank on the support sequence, including at index zero. -/
theorem traceSupport_rank (x : ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, ∀ n : ℕ, p ∈ traceSupport x n ↔ r ∣ n := by
  suffices ∃ r : ℕ, ∀ n : ℕ, 0 < n → (p ∈ traceSupport x n ↔ r ∣ n) by
    obtain ⟨r, hr⟩ := this
    refine ⟨r, fun n => ?_⟩
    cases n with
    | zero => simp [traceSupport_zero, hp]
    | succ n => exact hr _ (Nat.succ_pos n)
  by_cases hodd : p = 2
  · subst p
    by_cases hden : 2 ∣ x.den
    · exact ⟨0, fun n hn =>
        by simp [traceSupport_denominator_excluded x 2 n Nat.prime_two hden hn, hn.ne']⟩
    · exact ⟨_, fun n _ => traceSupport_two_iff x n hden⟩
  · exact traceSupport_odd_rank x p hp hodd

/-- Intersecting two numerator supports takes the greatest common divisor of their indices. -/
theorem traceSupport_gcd (x : ℚ) (m n : ℕ) :
    traceSupport x (m.gcd n) = traceSupport x m ∩ traceSupport x n := by
  ext p
  by_cases hp : p.Prime
  · obtain ⟨r, hr⟩ := traceSupport_rank x p hp
    simp only [Set.mem_inter_iff, hr, Nat.dvd_gcd_iff]
  · have h (k : ℕ) : p ∉ traceSupport x k := fun hmem => hp hmem.1
    simp [h]

/-- Divisibility of indices implies inclusion of reduced numerator supports. -/
theorem traceSupport_mono (x : ℚ) {m n : ℕ} (hmn : m ∣ n) :
    traceSupport x m ⊆ traceSupport x n := by
  intro p hp
  have h : traceSupport x m = traceSupport x m ∩ traceSupport x n := by
    simpa only [Nat.gcd_eq_left hmn] using traceSupport_gcd x m n
  exact (h ▸ hp).2

/-- The least positive index with a given support divides every positive index with that support. -/
theorem traceSupport_min_dvd (x : ℚ) (m n : ℕ) (hm : 0 < m)
    (heq : traceSupport x n = traceSupport x m)
    (hmin : ∀ k : ℕ, 0 < k → traceSupport x k = traceSupport x m → m ≤ k) :
    m ∣ n := by
  have hsupport : traceSupport x (m.gcd n) = traceSupport x m := by
    rw [traceSupport_gcd, heq, Set.inter_self]
  have hgcd : m.gcd n = m := le_antisymm (Nat.gcd_le_left n hm)
    (hmin _ (Nat.gcd_pos_of_pos_left n hm) hsupport)
  simpa only [hgcd] using Nat.gcd_dvd_right m n

/-- Starting at the quotient trace of a power multiplies all subsequent indices. -/
theorem tracePolynomial_comp (x : ℚ) (m n : ℕ) :
    tracePolynomial (tracePolynomial x m) n = tracePolynomial x (m * n) := by
  let K := AlgebraicClosure ℚ
  let f : ℚ →+* K := algebraMap ℚ K
  let s := f x
  have h2 : (2 : K) ≠ 0 := by norm_num
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4) (by decide : 0 < 2)
  let a := (s + y) / 2
  let b := (s - y) / 2
  have hs : a + b = s := by
    change (s + y) / 2 + (s - y) / 2 = s
    rw [← add_div, div_eq_iff h2]
    ring
  have hab : a * b = 1 := by
    change ((s + y) / 2) * ((s - y) / 2) = 1
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination -hy
  have hpow : a ^ m * b ^ m = 1 := by rw [← mul_pow, hab, one_pow]
  apply f.injective
  simp only [tracePolynomial_map]
  change tracePolynomial (tracePolynomial s m) n = tracePolynomial s (m * n)
  rw [← hs, tracePolynomial_roots a b hab m, tracePolynomial_roots a b hab (m * n),
    tracePolynomial_roots _ _ hpow, ← pow_mul, ← pow_mul]

/-- The same index multiplication identity for the actual reduced numerator supports. -/
theorem traceSupport_mul (x : ℚ) (m n : ℕ) :
    traceSupport (tracePolynomial x m) n = traceSupport x (m * n) := by
  simp only [traceSupport, tracePolynomial_comp]

end LSE
