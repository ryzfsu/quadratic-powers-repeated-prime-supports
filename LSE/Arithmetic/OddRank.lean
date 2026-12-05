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

theorem tracePolynomial_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (n : ℕ) : f (tracePolynomial x n) = tracePolynomial (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact map_ofNat f 2
  | one => rfl
  | more n hn hn' => simp only [tracePolynomial, map_sub, map_mul, hn, hn']

theorem tracePolynomial_roots {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    tracePolynomial (a+b) n = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n hn hn' =>
    rw [tracePolynomial, hn, hn']
    calc
      _ = (a+b)*(a^(n+1)+b^(n+1)) - (a*b)*(a^n+b^n) := by rw [hab, one_mul]
      _ = _ := by simp only [pow_succ]; ring

theorem tracePolynomial_field_rank {F : Type*} [Field F] (x : F) (h2 : (2:F) ≠ 0) :
    ∃ r : ℕ, ∀ n : ℕ, tracePolynomial x n = 2 ↔ r ∣ n := by
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  let s := f x
  have hk : (2:K) ≠ 0 := by intro hz; apply h2; apply f.injective; rw [map_ofNat, map_zero]; exact hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4) (by decide : 0 < 2)
  let a := (s+y)/2
  let b := (s-y)/2
  have hs : a+b=s := by
    change (s+y)/2+(s-y)/2 = s
    rw [← add_div, div_eq_iff hk]
    ring
  have hab : a*b=1 := by
    change ((s+y)/2)*((s-y)/2) = 1
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hk hk)]
    linear_combination -hy
  refine ⟨orderOf a, fun n => ?_⟩
  have hpow : a^n*b^n = 1 := by rw [←mul_pow, hab, one_pow]
  have hval : f (tracePolynomial x n) = a^n + b^n := by
    rw [tracePolynomial_map]; change tracePolynomial s n = _; rw [←hs, tracePolynomial_roots a b hab]
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    have hsum : a^n+b^n = 2 := by rw [← hval,h]; exact map_ofNat f 2
    have hsq : (a^n-1)^2=0 := by linear_combination a^n*hsum-hpow
    have he : a^n-1=0 := (sq_eq_zero_iff).mp hsq
    exact sub_eq_zero.mp he
  · intro h
    have hb : b^n=1 := by simpa [h] using hpow
    apply f.injective
    rw [hval,h,hb,map_ofNat]; norm_num

end LSE
