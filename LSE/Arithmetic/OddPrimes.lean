/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddRank

@[expose] public section

set_option warningAsError true

namespace LSE

def homogeneousTrace {R : Type*} [CommRing R] (a b : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | n+2 => a * homogeneousTrace a b (n+1) - b^2 * homogeneousTrace a b n

theorem homogeneousTrace_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) (n : ℕ) : f (homogeneousTrace a b n) = homogeneousTrace (f a) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact map_ofNat f 2
  | one => rfl
  | more n hn hn' => simp only [homogeneousTrace, map_sub, map_mul, map_pow, hn, hn']

theorem homogeneousTrace_scale {F : Type*} [Field F] (a b : F) (hb : b≠0) (n : ℕ) :
    homogeneousTrace a b n = tracePolynomial (a/b) n * b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [homogeneousTrace, tracePolynomial]
  | one => simp [homogeneousTrace, tracePolynomial,hb]
  | more n hn hn' =>
    rw [homogeneousTrace, hn, hn', tracePolynomial]
    simp only [pow_succ]
    field_simp

theorem homogeneousTrace_zero_right {F : Type*} [CommRing F] (a : F) :
    ∀ n : ℕ, homogeneousTrace a 0 (n+1) = a^(n+1) := by
  intro n
  induction n with
  | zero => simp [homogeneousTrace]
  | succ n ih => rw [homogeneousTrace, ih]; simp [pow_succ]; ring

theorem traceSupport_raw (x : ℚ) (n : ℕ) : ∃ c : ℤ,
      2*(x.den:ℤ)^n-homogeneousTrace x.num (x.den:ℤ) n = c*((2-tracePolynomial x n)/4).num ∧
      4*(x.den:ℤ)^n=c*(((2-tracePolynomial x n)/4).den:ℤ) := by
    let a := x.num
    let b : ℤ := x.den
    have hb : b≠0 := Int.ofNat_ne_zero.mpr (Rat.den_nz x)
    have hbq : (b:ℚ)≠0 := Int.cast_ne_zero.mpr hb
    have hx : (a:ℚ)/(b:ℚ)=x := by simpa [a,b] using Rat.num_div_den x
    change ∃ c:ℤ,2*b^n-homogeneousTrace a b n=c*_ ∧ 4*b^n=c*_
    apply Rat.num_den_mk (mul_ne_zero (by norm_num : (4:ℤ) ≠ 0) (pow_ne_zero n hb))
    rw [Rat.divInt_eq_div]
    push_cast
    have ht := homogeneousTrace_map (Int.castRingHom ℚ) a b n
    simp only [Int.coe_castRingHom] at ht
    rw [ht, homogeneousTrace_scale _ _ hbq, hx]
    field_simp
theorem traceSupport_denominator_excluded (x : ℚ) (p n : ℕ) (hp : p.Prime)
    (hbad' : p ∣ x.den) (hn : 0<n) : p ∉ traceSupport x n := by
    let : Fact p.Prime := ⟨hp⟩
    let a := x.num
    let b : ℤ := x.den
    have hbad : (b:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr (Int.natCast_dvd_natCast.mpr hbad')
    obtain ⟨c,hnum,_⟩ := traceSupport_raw x n
    have ha : (a : ZMod p) ≠ 0 := by
      intro ha
      have ha' := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
      have hb' := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hbad)
      have hd := Nat.dvd_gcd ha' hb'
      rw [show a.natAbs.gcd x.den = 1 from x.reduced] at hd
      exact hp.not_dvd_one hd
    have ht := homogeneousTrace_map (Int.castRingHom (ZMod p)) a b n
    change ((homogeneousTrace a b n : ℤ):ZMod p) = homogeneousTrace (a:ZMod p) (b:ZMod p) n at ht
    rw [hbad] at ht
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [homogeneousTrace_zero_right] at ht
    have hpos : 0 < m+1 := Nat.succ_pos _
    rintro ⟨_,hs⟩
    have hva := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.natCast_dvd.mpr hs)
    have hc := congrArg (Int.castRingHom (ZMod p)) hnum
    change ((2*b^(m+1)-homogeneousTrace a b (m+1):ℤ):ZMod p) = ((c*((2-tracePolynomial x (m+1))/4).num:ℤ):ZMod p) at hc
    push_cast at hc
    rw [hva, ht, hbad] at hc
    simp [pow_ne_zero (m+1) ha] at hc
theorem traceSupport_odd_rank (x : ℚ) (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ r : ℕ, ∀ n : ℕ, 0 < n → (p ∈ traceSupport x n ↔ r ∣ n) := by
  let : Fact p.Prime := ⟨hp⟩
  let a := x.num
  let b : ℤ := x.den
  let F := ZMod p
  have h2 : (2 : ZMod p)≠0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact hodd ((Nat.dvd_prime Nat.prime_two).1 h' |>.resolve_left hp.ne_one)
  have h4 : (4 : ZMod p) ≠ 0 := by simpa only [show (4:ZMod p)=2*2 by norm_num] using mul_ne_zero h2 h2
  by_cases hbad : (b : ZMod p)=0
  · refine ⟨0,fun n hn => ?_⟩
    have hd := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hbad)
    simp [traceSupport_denominator_excluded x p n hp hd hn,hn.ne']
  · obtain ⟨r,hr⟩ := tracePolynomial_field_rank ((a:ZMod p)/(b:ZMod p)) h2
    refine ⟨r,fun n _ => ?_⟩
    rw [← hr]
    obtain ⟨c,hnum,hden⟩ := traceSupport_raw x n
    have ht := homogeneousTrace_map (Int.castRingHom (ZMod p)) a b n
    change ((homogeneousTrace a b n : ℤ):ZMod p) = homogeneousTrace (a:ZMod p) (b:ZMod p) n at ht
    rw [homogeneousTrace_scale _ _ hbad] at ht
    have hc : (c : ZMod p) ≠ 0 := by
      intro hc
      have hh := congrArg (Int.castRingHom (ZMod p)) hden
      have hh' : (4:ZMod p) * (b:ZMod p)^n = (c:ZMod p) * (((2-tracePolynomial x n)/4).den:ZMod p) := by exact_mod_cast hh
      rw [hc,zero_mul] at hh'
      exact mul_ne_zero h4 (pow_ne_zero n hbad) hh'
    have hh := congrArg (Int.castRingHom (ZMod p)) hnum
    have he : (2-tracePolynomial ((a:ZMod p)/(b:ZMod p)) n) * (b:ZMod p)^n =
        (c:ZMod p) * (((2-tracePolynomial x n)/4).num:ZMod p) := by
      rw [sub_mul, ←ht]; exact_mod_cast hh
    change (p.Prime ∧ p ∣ ((2-tracePolynomial x n)/4).num.natAbs) ↔ _
    rw [and_iff_right hp, ←Int.natCast_dvd, ←ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      rw [h,mul_zero] at he
      exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero n hbad))).symm
    · intro h
      rw [h,sub_self,zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hc

end LSE
