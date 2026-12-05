/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.OddPrimes

@[expose] public section

set_option warningAsError true

namespace LSE

private theorem homogeneousTrace_reduced (x : ℚ) (n : ℕ) :
    (homogeneousTrace x.num (x.den : ℤ) n).natAbs.Coprime (x.den ^ n) := by
  change Nat.gcd _ _ = 1
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hnum := hd.trans (Nat.gcd_dvd_left _ _)
  have hpow := hd.trans (Nat.gcd_dvd_right _ _)
  cases n with
  | zero => exact hp.not_dvd_one (by simpa using hpow)
  | succ n =>
    have hden : p ∣ x.den := hp.dvd_of_dvd_pow hpow
    have hpnum : ¬ p ∣ x.num.natAbs := by
      intro hn
      have hg := Nat.dvd_gcd hn hden
      rw [show x.num.natAbs.gcd x.den = 1 from x.reduced] at hg
      exact hp.not_dvd_one hg
    let : Fact p.Prime := ⟨hp⟩
    have hb : ((x.den : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd_natCast.mpr hden)
    have ha : (x.num : ZMod p) ≠ 0 := by
      intro ha
      exact hpnum (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha))
    have ht := homogeneousTrace_map (Int.castRingHom (ZMod p)) x.num (x.den : ℤ) (n + 1)
    change ((homogeneousTrace x.num (x.den : ℤ) (n + 1) : ℤ) : ZMod p) =
      homogeneousTrace (x.num : ZMod p) ((x.den : ℤ) : ZMod p) (n + 1) at ht
    rw [hb, homogeneousTrace_zero_right] at ht
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hnum)
    exact pow_ne_zero _ ha (ht.symm.trans hz)

/-- The rational power trace has exactly the powered denominator at every index. -/
theorem tracePolynomial_den (x : ℚ) (n : ℕ) : (tracePolynomial x n).den = x.den ^ n := by
  let a := homogeneousTrace x.num (x.den : ℤ) n
  let b : ℤ := (x.den : ℤ) ^ n
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : a.natAbs.Coprime b.natAbs := by
    simpa [a, b, Int.natAbs_pow] using homogeneousTrace_reduced x n
  have hx : (a : ℚ) = tracePolynomial x n * (b : ℚ) := by
    dsimp [a, b]
    have ht := homogeneousTrace_map (Int.castRingHom ℚ) x.num (x.den : ℤ) n
    simp only [Int.coe_castRingHom, Int.cast_natCast] at ht
    rw [ht, homogeneousTrace_scale _ _ (by positivity : (x.den : ℚ) ≠ 0), Rat.num_div_den]
    rw [Int.cast_pow, Int.cast_natCast]
  have he : tracePolynomial x n = (a : ℚ) / (b : ℚ) :=
    (eq_div_iff (Int.cast_ne_zero.mpr hb.ne')).2 hx.symm
  rw [he]
  simpa only [b, Int.natAbs_natCast, Int.natAbs_pow] using
    congrArg Int.natAbs (Rat.den_div_eq_of_coprime hb hc)

/-- A trace of denominator two can occur only at the first positive index. -/
theorem tracePolynomial_index_eq_one_of_den_eq_two {x : ℚ} {g : ℕ} (hg : 0 < g)
    (h : (tracePolynomial x g).den = 2) : g = 1 := by
  rw [tracePolynomial_den] at h
  have hb : 2 ≤ x.den := by
    have hne : x.den ≠ 1 := by
      intro he
      simp [he] at h
    have hp := x.den_pos
    omega
  by_contra hg'
  have hh : x.den ^ 2 ∣ x.den ^ g := pow_dvd_pow _ (by omega)
  rw [h] at hh
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hh
  have hfour : 4 ≤ x.den ^ 2 := by nlinarith
  omega

/-- The exceptional circular trace cannot arise at a proper positive power. -/
theorem tracePolynomial_exceptional_pullback {x : ℚ} {g : ℕ} (hg : 0 < g)
    (h : |tracePolynomial x g| = 1 / 2) : g = 1 ∧ |x| = 1 / 2 := by
  have hd : (tracePolynomial x g).den = 2 := by
    by_cases hs : 0 ≤ tracePolynomial x g
    · rw [abs_of_nonneg hs] at h
      rw [h]
      decide +kernel
    · rw [abs_of_neg (lt_of_not_ge hs)] at h
      have he : tracePolynomial x g = -(1 / 2 : ℚ) := by linarith
      rw [he]
      decide +kernel
  have he := tracePolynomial_index_eq_one_of_den_eq_two hg hd
  exact ⟨he, by simpa only [he, tracePolynomial] using h⟩

end LSE
