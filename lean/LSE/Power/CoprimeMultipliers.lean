/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Power.PrimeCriterion

@[expose] public section

set_option warningAsError true

namespace LSE

/-- The numerator of the powered invariant before reduction. -/
def poweredInvariantNum (A B : ℤ) (n : ℕ) : ℤ :=
  homogeneousTrace (A - 2 * B) B n + 2 * B ^ n

/-- The projective invariant at the powered source has the displayed numerator and denominator. -/
theorem tracePolynomial_poweredInvariant (A B : ℤ) (hB : B ≠ 0) (n : ℕ) :
    tracePolynomial ((A : ℚ) / B - 2) n = (poweredInvariantNum A B n : ℚ) / (B : ℚ) ^ n - 2 := by
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have ht := homogeneousTrace_map (Int.castRingHom ℚ) (A - 2 * B) B n
  change (↑(homogeneousTrace (A - 2 * B) B n) : ℚ) = homogeneousTrace (↑(A - 2 * B)) (B : ℚ) n at ht
  push_cast at ht
  rw [homogeneousTrace_scale _ _ hBq] at ht
  have hx : ((A : ℚ) - 2 * B) / B = (A : ℚ) / B - 2 := by field_simp
  rw [hx] at ht
  simp only [poweredInvariantNum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ht]
  field_simp
  ring

/-- At a positive power, the displayed coordinates are still primitive. -/
theorem poweredInvariant_coprime {A B : ℤ} (hAB : A.natAbs.Coprime B.natAbs)
    {n : ℕ} (hn : 0 < n) : (poweredInvariantNum A B n).natAbs.Coprime (B ^ n).natAbs := by
  rw [Int.natAbs_pow]
  apply Nat.Coprime.pow_right
  by_contra hc
  have hg : (poweredInvariantNum A B n).natAbs.gcd B.natAbs ≠ 1 := hc
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
  have hB : (p : ℤ) ∣ B := Int.natCast_dvd.mpr (dvd_trans hd (Nat.gcd_dvd_right _ _))
  have hN : (p : ℤ) ∣ poweredInvariantNum A B n :=
    Int.natCast_dvd.mpr (dvd_trans hd (Nat.gcd_dvd_left _ _))
  let : Fact p.Prime := ⟨hp⟩
  have hBz : (B : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hB
  have hAz : (A : ZMod p) ≠ 0 := by
    intro hz
    have hA := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hz
    exact hp.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hA) (Int.natCast_dvd.mp hB))
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hN
  have ht := homogeneousTrace_map (Int.castRingHom (ZMod p)) (A - 2 * B) B n
  change (↑(homogeneousTrace (A - 2 * B) B n) : ZMod p) =
    homogeneousTrace (↑(A - 2 * B)) (B : ZMod p) n at ht
  push_cast at ht
  rw [hBz, mul_zero, sub_zero] at ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [homogeneousTrace_zero_right] at ht
  simp only [poweredInvariantNum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ht,
    hBz, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero] at hz
  exact (pow_ne_zero _ hAz) hz

private theorem exists_circular_roots (A B : ℕ) (hA : A < 4 * B) :
    ∃ u v : ℂ, (u + v) ^ 2 = (A : ℂ) ∧ u * v = (B : ℂ) ∧ ‖u‖ = ‖v‖ ∧ u ≠ v := by
  let s := Real.sqrt (A : ℝ)
  let d := Real.sqrt (4 * (B : ℝ) - A)
  let u : ℂ := ((s : ℂ) + (d : ℂ) * Complex.I) / 2
  let v : ℂ := ((s : ℂ) - (d : ℂ) * Complex.I) / 2
  have hAR : (A : ℝ) < 4 * (B : ℝ) := by exact_mod_cast hA
  have hs : s ^ 2 = (A : ℝ) := Real.sq_sqrt (by positivity)
  have hd : d ^ 2 = 4 * (B : ℝ) - A := Real.sq_sqrt (by linarith)
  have hdpos : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hsC : (s : ℂ) ^ 2 = (A : ℂ) := by exact_mod_cast hs
  have hdC : (d : ℂ) ^ 2 = 4 * (B : ℂ) - A := by exact_mod_cast hd
  have hconj : (starRingEnd ℂ) u = v := by
    simp only [u, v, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · have hsum : u + v = (s : ℂ) := by dsimp [u, v]; ring
    rw [hsum, hsC]
  · dsimp [u, v]
    linear_combination (hsC + hdC - (d : ℂ) ^ 2 * Complex.I_sq) / 4
  · rw [← hconj, Complex.norm_conj]
  · intro h
    have hdCne : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hzero : (d : ℂ) * Complex.I = 0 := by
      dsimp [u, v] at h
      linear_combination h
    exact mul_ne_zero hdCne Complex.I_ne_zero hzero

def gs (z : ℂ) (n : ℕ) : ℂ := ∑ j ∈ Finset.range n, z ^ j

private theorem norm_gs_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖gs z n‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖z ^ j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow, hz]

private theorem norm_power_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖z ^ n * (z - 1)‖ + ‖z ^ n - 1‖ := norm_add_le _ _
      _ ≤ ((n + 1 : ℕ) : ℝ) * ‖z - 1‖ := by
        rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]
        linarith

private theorem norm_gs_sub_count_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    2 * ‖gs z n - (n : ℂ)‖ ≤ (n : ℝ) * ((n : ℝ) - 1) * ‖z - 1‖ := by
  induction n with
  | zero => simp [gs]
  | succ n ih =>
    have hrec : gs z (n + 1) - ((n + 1 : ℕ) : ℂ) = (gs z n - n) + (z ^ n - 1) := by
      simp only [gs, Finset.sum_range_succ, Nat.cast_succ]
      ring
    have h := norm_add_le (gs z n - (n : ℂ)) (z ^ n - 1)
    have hp := norm_power_sub_one_le hz n
    rw [hrec, Nat.cast_succ]
    nlinarith only [h, hp, ih]

private theorem norm_gs_ge_one {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : ‖z‖ = 1)
    (hclose : (q : ℝ) * ‖z - 1‖ ≤ 2) : 1 ≤ ‖gs z q‖ := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h := norm_gs_sub_count_le hz q
  have hm := mul_le_mul_of_nonneg_right hclose (sub_nonneg.mpr hqR)
  have hn := norm_le_norm_add_norm_sub (gs z q) (q : ℂ)
  rw [Complex.norm_natCast] at hn
  nlinarith only [h, hm, hn]

private theorem oddLehmer_cast_complex (A B : ℤ) (m : ℕ) :
    (↑(oddLehmer A B m) : ℂ) = oddLehmer (A : ℂ) (B : ℂ) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [oddLehmer]
  | one => simp [oddLehmer]
  | more m h₀ h₁ =>
      simp only [oddLehmer, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, h₀, h₁]

private theorem homogeneousTrace_of_pair (u v : ℂ) (n : ℕ) :
    homogeneousTrace (u ^ 2 + v ^ 2) (u * v) n = u ^ (2 * n) + v ^ (2 * n) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [homogeneousTrace]
  | one => norm_num [homogeneousTrace]
  | more n h₀ h₁ =>
      rw [homogeneousTrace, h₀, h₁]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, show 2 * (n + 2) = 2 * n + 4 by omega]
      simp only [pow_add]
      ring

/-- The powered primitive numerator agrees with the squared trace of the power pair. -/
theorem poweredInvariantNum_root_pair (A B : ℤ) (u v : ℂ) (n : ℕ)
    (hA : (u + v) ^ 2 = (A : ℂ)) (hB : u * v = (B : ℂ)) :
    ((poweredInvariantNum A B n : ℤ) : ℂ) = (u ^ n + v ^ n) ^ 2 := by
  have ht := homogeneousTrace_map (Int.castRingHom ℂ) (A - 2 * B) B n
  change (↑(homogeneousTrace (A - 2 * B) B n) : ℂ) = homogeneousTrace (↑(A - 2 * B)) (B : ℂ) n at ht
  push_cast at ht
  have heq : ((A : ℂ) - 2 * B) = u ^ 2 + v ^ 2 := by rw [← hA, ← hB]; ring
  rw [heq, ← hB, homogeneousTrace_of_pair] at ht
  simp only [poweredInvariantNum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, ht,
    ← hB, mul_pow, pow_mul]
  ring

private theorem norm_quotient_chord_oddLehmer (A B : ℤ) (u v : ℂ) (m : ℕ)
    (hA : (u + v) ^ 2 = (A : ℂ)) (hB : u * v = (B : ℂ)) (hv : v ≠ 0) :
    ‖(u / v) ^ (2 * m + 1) - 1‖ * ‖v‖ ^ (2 * m) =
      ‖u / v - 1‖ * ‖(↑(oddLehmer A B m) : ℂ)‖ := by
  have hp : ((u / v) ^ (2 * m + 1) - 1) * v ^ (2 * m + 1) =
      u ^ (2 * m + 1) - v ^ (2 * m + 1) := by
    rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hv), one_mul]
  have hstep : (u / v - 1) * v = u - v := by
    rw [sub_mul, div_mul_cancel₀ _ hv, one_mul]
  have hf := oddLehmer_mul_root_difference (A : ℂ) (B : ℂ) u v hA hB m
  rw [← oddLehmer_cast_complex A B m] at hf
  have h : ((u / v) ^ (2 * m + 1) - 1) * v ^ (2 * m) =
      (u / v - 1) * ((oddLehmer A B m : ℤ) : ℂ) := by
    apply mul_right_cancel₀ hv
    calc
      _ = ((u / v) ^ (2 * m + 1) - 1) * v ^ (2 * m + 1) := by rw [pow_succ v, mul_assoc]
      _ = _ := hp
      _ = (u - v) * ((oddLehmer A B m : ℤ) : ℂ) := hf.symm
      _ = _ := by rw [← hstep]; ring
  simpa only [norm_mul, norm_pow] using congrArg norm h

private theorem oddLehmer_norm_bounds {A B : ℤ} {m : ℕ}
    (h : (oddLehmer A B m).natAbs = 1 ∨ (oddLehmer A B m).natAbs = 2 * m + 1) :
    1 ≤ ‖(↑(oddLehmer A B m) : ℂ)‖ ∧ ‖(↑(oddLehmer A B m) : ℂ)‖ ≤ ((2 * m + 1 : ℕ) : ℝ) := by
  let l := oddLehmer A B m
  have hnorm : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  change l.natAbs = 1 ∨ l.natAbs = 2 * m + 1 at h
  change 1 ≤ ‖(l : ℂ)‖ ∧ ‖(l : ℂ)‖ ≤ _
  rw [hnorm]
  exact_mod_cast (show 1 ≤ l.natAbs ∧ l.natAbs ≤ 2 * m + 1 by omega)

/-- Coprime powering excludes a prime-step support collision in the circular sector
at and above the denominator threshold. -/
theorem circular_coprime_powered_step_ne {A B m q : ℕ} (_hA : 0 < A) (hAB4 : A < 4 * B)
    (hB : 2 ≤ B) (hAB : A.Coprime B) (hq : 3 ≤ q)
    (hp : (2 * m + 1).Prime) (hp5 : 5 ≤ 2 * m + 1)
    (hqp : q.Coprime (2 * m + 1)) (hbound : q * (2 * m + 1) ≤ B ^ m) :
    traceSupport ((A : ℚ) / B - 2) (q * (2 * m + 1)) ≠ traceSupport ((A : ℚ) / B - 2) q := by
  let p := 2 * m + 1
  let x := (A : ℚ) / B - 2
  let C := poweredInvariantNum (A : ℤ) (B : ℤ) q
  let D := (B : ℤ) ^ q
  have hBz : (B : ℤ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hABz : ((A : ℤ)).natAbs.Coprime ((B : ℤ)).natAbs := by simpa using hAB
  have hCD : C.natAbs.Coprime D.natAbs := poweredInvariant_coprime hABz (by omega)
  have hD : D ≠ 0 := pow_ne_zero q hBz
  have hxq : tracePolynomial x q = (C : ℚ) / D - 2 := by
    simpa only [x, C, D, Int.cast_natCast, Int.cast_pow] using
      tracePolynomial_poweredInvariant (A : ℤ) (B : ℤ) hBz q
  intro hcollision
  change traceSupport x (q * p) = traceSupport x q at hcollision
  have hsub : traceSupport x p ⊆ traceSupport x q := by
    rw [← hcollision]
    exact traceSupport_mono x (dvd_mul_left p q)
  have hbase : traceSupport x p = traceSupport x 1 := by
    have hgcd : p.gcd q = 1 := hqp.symm.gcd_eq_one
    rw [← hgcd, traceSupport_gcd]
    exact (Set.inter_eq_left.mpr hsub).symm
  have hpower : traceSupport ((C : ℚ) / D - 2) p = traceSupport ((C : ℚ) / D - 2) 1 := by
    rw [← hxq, traceSupport_mul, traceSupport_mul, mul_one]
    exact hcollision
  have hbL := oddLehmer_norm_bounds
    ((traceSupport_eq_iff_oddLehmer_natAbs hBz hABz m hp hp5).mp
      (by simpa only [x, p, Int.cast_natCast] using hbase))
  have hqL := oddLehmer_norm_bounds
    ((traceSupport_eq_iff_oddLehmer_natAbs hD hCD m hp hp5).mp hpower)
  obtain ⟨u, v, hs, huv, hnorm, hne⟩ := exists_circular_roots A B hAB4
  have hv : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at huv
    exact (by exact_mod_cast (show B ≠ 0 by omega) : (B : ℂ) ≠ 0) huv.symm
  have hz : ‖u / v‖ = 1 := by rw [norm_div, hnorm, div_self (norm_pos_iff.mpr hv).ne']
  have hz1 : 0 < ‖u / v - 1‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hne ((div_eq_one_iff_eq hv).mp (sub_eq_zero.mp h))
  have hvB : ‖v‖ ^ 2 = (B : ℝ) := by
    have h := congrArg norm huv
    simpa only [norm_mul, hnorm, Complex.norm_natCast, pow_two] using h
  have hvpow : ‖v‖ ^ (2 * m) = (B : ℝ) ^ m := by rw [pow_mul, hvB]
  have huq : (u ^ q + v ^ q) ^ 2 = (C : ℂ) :=
    (poweredInvariantNum_root_pair (A : ℤ) (B : ℤ) u v q (by exact_mod_cast hs)
      (by exact_mod_cast huv)).symm
  have hvq : u ^ q * v ^ q = (D : ℂ) := by rw [← mul_pow, huv]; simp [D]
  have hvpowq : ‖v ^ q‖ ^ (2 * m) = (B : ℝ) ^ (q * m) := by
    rw [norm_pow, ← pow_mul, show q * (2 * m) = 2 * (q * m) by ring, pow_mul, hvB]
  have hchord := norm_quotient_chord_oddLehmer (A : ℤ) (B : ℤ) u v m
    (by exact_mod_cast hs) (by exact_mod_cast huv) hv
  rw [hvpow] at hchord
  have hqchord := norm_quotient_chord_oddLehmer C D (u ^ q) (v ^ q) m huq hvq (pow_ne_zero _ hv)
  rw [← div_pow, hvpowq, ← pow_mul] at hqchord
  change ‖(u / v) ^ (q * p) - 1‖ * (B : ℝ) ^ (q * m) =
    ‖(u / v) ^ q - 1‖ * ‖(↑(oddLehmer C D m) : ℂ)‖ at hqchord
  have hnorm2 : ‖u / v - 1‖ ≤ 2 := by simpa only [hz, norm_one, one_add_one_eq_two] using norm_sub_le (u / v) 1
  have hboundR : (q : ℝ) * (p : ℝ) ≤ (B : ℝ) ^ m := by exact_mod_cast hbound
  have hclose : (q : ℝ) * ‖(u / v) ^ p - 1‖ ≤ 2 := by
    have hr : ‖(u / v) ^ p - 1‖ * (B : ℝ) ^ m ≤ 2 * (p : ℝ) := by
      rw [hchord]
      exact mul_le_mul hnorm2 hbL.2 (norm_nonneg _) (by norm_num)
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    apply le_of_mul_le_mul_right (a := (p : ℝ)) _ hpR
    calc
      _ ≤ (B : ℝ) ^ m * ‖(u / v) ^ p - 1‖ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hboundR (norm_nonneg _)
      _ ≤ _ := by rwa [mul_comm ((B : ℝ) ^ m)]
  have hw : ‖(u / v) ^ p‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hgsw := norm_gs_ge_one (show 1 ≤ q by omega) hw hclose
  have hgsz := norm_gs_le hz q
  have ht (y : ℂ) : ‖y ^ q - 1‖ = ‖gs y q‖ * ‖y - 1‖ := by
    rw [← geom_sum_mul y q, norm_mul]
    rfl
  have hscale : ‖(↑(oddLehmer C D m) : ℂ)‖ * ‖gs (u / v) q‖ =
      (B : ℝ) ^ ((q - 1) * m) * ‖(↑(oddLehmer (A : ℤ) (B : ℤ) m) : ℂ)‖ * ‖gs ((u / v) ^ p) q‖ := by
    have he : q * m = m + (q - 1) * m := by
      nth_rw 1 [show q = 1 + (q - 1) by omega]
      ring
    rw [mul_comm q p, pow_mul (u / v) p q, ht ((u / v) ^ p), ht (u / v),
      he, pow_add (B : ℝ) m ((q - 1) * m)] at hqchord
    have hr : ‖gs ((u / v) ^ p) q‖ * (‖(u / v) ^ p - 1‖ * (B : ℝ) ^ m) * (B : ℝ) ^ ((q - 1) * m) =
        ‖gs (u / v) q‖ * ‖u / v - 1‖ * ‖(↑(oddLehmer C D m) : ℂ)‖ := by
      linear_combination hqchord
    rw [hchord] at hr
    apply mul_right_cancel₀ hz1.ne'
    linear_combination -hr
  have hlow : (B : ℝ) ^ ((q - 1) * m) ≤ (p : ℝ) * (q : ℝ) := by
    calc
      _ = ((B : ℝ) ^ ((q - 1) * m) * 1) * 1 := by ring
      _ ≤ (B : ℝ) ^ ((q - 1) * m) * ‖(↑(oddLehmer (A : ℤ) (B : ℤ) m) : ℂ)‖ *
          ‖gs ((u / v) ^ p) q‖ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hbL.1 (by positivity)) hgsw zero_le_one (by positivity)
      _ = _ := hscale.symm
      _ ≤ _ := mul_le_mul hqL.2 hgsz (norm_nonneg _) (by positivity)
  have hlt : B ^ m < B ^ ((q - 1) * m) :=
    Nat.pow_lt_pow_right (by omega) (by
      have hm : 0 < m := by omega
      have hq' : 1 < q - 1 := by omega
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq' hm)
  have hltR : (B : ℝ) ^ m < (B : ℝ) ^ ((q - 1) * m) := by exact_mod_cast hlt
  nlinarith only [hboundR, hlow, hltR]

/-- Apply coprime powering to any source on the original orbit, with its own
reduced numerator and denominator. -/
theorem circular_coprime_powered_step_at_source_ne (x : ℚ) {h A B m q : ℕ}
    (hsource : tracePolynomial x h = (A : ℚ) / B - 2) (hA : 0 < A) (hAB4 : A < 4 * B)
    (hB : 2 ≤ B) (hAB : A.Coprime B) (hq : 3 ≤ q)
    (hp : (2 * m + 1).Prime) (hp5 : 5 ≤ 2 * m + 1)
    (hqp : q.Coprime (2 * m + 1)) (hbound : q * (2 * m + 1) ≤ B ^ m) :
    traceSupport x ((q * h) * (2 * m + 1)) ≠ traceSupport x (q * h) := by
  have hne := circular_coprime_powered_step_ne hA hAB4 hB hAB hq hp hp5 hqp hbound
  rw [← hsource, traceSupport_mul, traceSupport_mul] at hne
  simpa only [← mul_assoc, mul_comm h q] using hne

private theorem thirteen_mul_index_le_two_pow {m : ℕ} (hm : 8 ≤ m) :
    13 * (2 * m + 1) ≤ 2 ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 8 + n := ⟨m - 8, by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 8 + (n + 1) = (8 + n) + 1 by omega, pow_succ]
    omega

/-- The uniform bounded-power range includes every odd or even power from 3 to 13
at every prime index at least 17. -/
theorem circular_coprime_powered_step_small_q_ne {A B m q : ℕ}
    (hA : 0 < A) (hAB4 : A < 4 * B) (hB : 2 ≤ B) (hAB : A.Coprime B)
    (hq3 : 3 ≤ q) (hq13 : q ≤ 13) (hp : (2 * m + 1).Prime) (hp17 : 17 ≤ 2 * m + 1) :
    traceSupport ((A : ℚ) / B - 2) (q * (2 * m + 1)) ≠ traceSupport ((A : ℚ) / B - 2) q := by
  have hcp : q.Coprime (2 * m + 1) := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (by omega : 0 < q) hd
    omega
  apply circular_coprime_powered_step_ne hA hAB4 hB hAB hq3 hp (by omega) hcp
  exact (Nat.mul_le_mul_right _ hq13).trans
    ((thirteen_mul_index_le_two_pow (by omega)).trans (Nat.pow_le_pow_left hB m))

private theorem three_mul_index_le_two_pow {m : ℕ} (hm : 6 ≤ m) :
    3 * (2 * m + 1) ≤ 2 ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 6 + n := ⟨m - 6, by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 6 + (n + 1) = (6 + n) + 1 by omega, pow_succ]
    omega

private theorem cube_eleven_bound_at_two :
    ∀ a : Fin 8, 0 < a.val → a.val.Coprime 2 →
      ¬ ((oddLehmer (poweredInvariantNum (a.val : ℤ) 2 3) 8 5).natAbs = 1 ∨
         (oddLehmer (poweredInvariantNum (a.val : ℤ) 2 3) 8 5).natAbs = 11) := by
  decide +kernel

/-- At the cubic source every prime at least eleven is excluded, including the
denominator-two endpoint below the general threshold. -/
theorem circular_coprime_cube_step_ne {A B m : ℕ}
    (hA : 0 < A) (hAB4 : A < 4 * B) (hB : 2 ≤ B) (hAB : A.Coprime B)
    (hp : (2 * m + 1).Prime) (hp11 : 11 ≤ 2 * m + 1) :
    traceSupport ((A : ℚ) / B - 2) (3 * (2 * m + 1)) ≠ traceSupport ((A : ℚ) / B - 2) 3 := by
  have hcp : Nat.Coprime 3 (2 * m + 1) := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  by_cases hm : 6 ≤ m
  · exact circular_coprime_powered_step_ne hA hAB4 hB hAB (by decide) hp (by omega) hcp
      ((three_mul_index_le_two_pow hm).trans (Nat.pow_le_pow_left hB m))
  have hm5 : m = 5 := by omega
  subst m
  by_cases hB3 : 3 ≤ B
  · exact circular_coprime_powered_step_ne hA hAB4 hB hAB (by decide) hp (by decide) hcp
      ((by decide : 3 * (2 * 5 + 1) ≤ 3 ^ 5).trans (Nat.pow_le_pow_left hB3 5))
  have hB2 : B = 2 := by omega
  subst B
  let x := (A : ℚ) / 2 - 2
  let C := poweredInvariantNum (A : ℤ) 2 3
  have hC : C.natAbs.Coprime (8 : ℤ).natAbs := by
    have hABz : ((A : ℤ)).natAbs.Coprime (2 : ℤ).natAbs := by simpa using hAB
    exact poweredInvariant_coprime hABz (by decide : 0 < 3)
  have hx : tracePolynomial x 3 = (C : ℚ) / 8 - 2 := by
    simpa [x, C, show (2 : ℚ) ^ 3 = 8 by norm_num] using
      tracePolynomial_poweredInvariant (A : ℤ) 2 (by decide) 3
  intro heq
  have hpow : traceSupport ((C : ℚ) / 8 - 2) (2 * 5 + 1) = traceSupport ((C : ℚ) / 8 - 2) 1 := by
    rw [← hx, traceSupport_mul, traceSupport_mul, mul_one]
    exact heq
  have hL := oddLehmer_natAbs_of_traceSupport_eq (A := C) (B := 8) (by decide) hC 5
    (by decide) (by decide) hpow
  exact cube_eleven_bound_at_two ⟨A, by omega⟩ hA hAB hL

end LSE
