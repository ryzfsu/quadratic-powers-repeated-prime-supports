/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Real.PositiveNorm
public import LSE.Real.SquareNorm

@[expose] public section

set_option warningAsError true

namespace LSE

private theorem negativeSquare_three_support_formulas {u v p : ℕ} (hv : 0 < v)
    (hc : u.Coprime v) :
    let J := u ^ 2 + 4 * v ^ 2
    let y := u ^ 2 + v ^ 2
    (p ∈ invariantSupport (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) 1 ↔
      p.Prime ∧ (if p = 2 then 8 ∣ J else p ∣ J)) ∧
    (p ∈ invariantSupport (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) 3 ↔
      p.Prime ∧ (if p = 2 then 8 ∣ J * y ^ 2 else p ∣ J * y ^ 2)) := by
  dsimp only
  let J := u ^ 2 + 4 * v ^ 2
  let y := u ^ 2 + v ^ 2
  have hV : (-(v ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (pow_pos hv 2).ne')
  have hJ : J.Coprime (v ^ 2) := by
    exact ((Nat.coprime_add_mul_right_right (v ^ 2) (u ^ 2) 4).mpr
      (hc.pow 2 2).symm).symm
  have hy : y.Coprime (v ^ 2) := by
    exact (Nat.coprime_add_self_right.mpr (hc.pow 2 2).symm).symm
  have h1 : invariantDiscriminant (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) 1 =
      (J : ℚ) / (4 * ((v ^ 2 : ℕ) : ℚ)) := by
    rw [invariantDiscriminant_one _ _ hV]
    push_cast [J]
    ring
  have h3 : invariantDiscriminant (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) 3 =
      ((J * y ^ 2 : ℕ) : ℚ) / (4 * (((v ^ 2) ^ 3 : ℕ) : ℚ)) := by
    rw [invariantDiscriminant_three _ _ hV]
    push_cast [J, y]
    ring
  simp only [invariantSupport, Set.mem_ofPred_eq, h1, h3]
  have hn (r : ℚ) : primeSupport r p ↔ primeSupport (-r) p := by
    simp [primeSupport, Int.natAbs_neg]
  constructor
  · rw [hn, ← neg_div]
    exact primeSupport_quarter_fraction (pow_pos hv 2) hJ
  · rw [hn, ← neg_div]
    exact primeSupport_quarter_fraction (pow_pos (pow_pos hv 2) 3)
      ((hJ.mul_left (hy.pow_left 2)).pow_right 3)

private theorem normMinusOne_root_pair (u v : ℕ) :
    ∃ r s : ℝ, r + s = u ∧ r * s = -(v : ℝ) ^ 2 := by
  let d : ℝ := √((u : ℝ)^2 + 4 * (v : ℝ)^2)
  have hd : d ^ 2 = (u : ℝ)^2 + 4 * (v : ℝ)^2 := Real.sq_sqrt (by positivity)
  refine ⟨((u : ℝ) + d)/2, ((u : ℝ) - d)/2, by ring, ?_⟩
  nlinarith

private theorem negativeTraceNumerator_root_pair {u v : ℕ} {r s : ℝ}
    (htrace : r + s = u) (hnorm : r * s = -(v : ℝ) ^ 2) (j : ℕ) :
    (negativeTraceNumerator u v j : ℝ) = r ^ j + s ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [negativeTraceNumerator]
  | one => simpa only [negativeTraceNumerator, pow_one] using htrace.symm
  | more n h₀ h₁ =>
    rw [negativeTraceNumerator]
    push_cast
    rw [h₀, h₁, ← htrace]
    have hneg : (v : ℝ) ^ 2 = -(r * s) := by rw [hnorm, neg_neg]
    rw [hneg]
    simp only [pow_succ]
    ring

/-- The trace-one definition agrees at every index with the signed square invariant. -/
theorem negativeSquareSupport_eq_invariant {u v j : ℕ} (hu : 0 < u) (hv : 0 < v) :
    negativeSquareSupport u v j = invariantSupport (u ^ 2 : ℕ) (-(v ^ 2 : ℕ) : ℤ) j := by
  obtain ⟨r, s, hr, hs⟩ := normMinusOne_root_pair u v
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvI : (-(v ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (pow_pos hv 2).ne')
  have hrs : r * s ≠ 0 := by rw [hs]; exact neg_ne_zero.mpr (pow_ne_zero _ hvR.ne')
  have hratio : algebraMap ℚ ℝ ((((u ^ 2 : ℕ) : ℤ) : ℚ) / (((-(v ^ 2 : ℕ) : ℤ)) : ℚ)) =
      (r + s) ^ 2 / (r * s) := by
    norm_cast
    simp [hr, hs, Rat.divInt_eq_div]
  have hpair := invariantDiscriminant_pair _ _ hvI r s (left_ne_zero_of_mul hrs)
    (right_ne_zero_of_mul hrs) hratio j
  have hd := negativeSquare_discriminant hu hv j
  apply congrArg (fun d ↦ {p | primeSupport d p})
  apply (algebraMap ℚ ℝ).injective
  rw [hpair, hd, ← negativeTraceNumerator_root_pair hr hs, ← mul_pow, hs]
  simp only [map_sub, map_div₀, map_one, map_pow, map_natCast, map_neg, map_ofNat, map_mul]
  rw [neg_pow]
  field_simp
  ring

/-- A negative square-norm source retains negative square norm at odd powers. -/
theorem negativeSquareSupport_reindex_odd {u v g : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hg : Odd g) (k : ℕ) :
    negativeSquareSupport u v (k * g) =
      invariantSupport (negativeTraceNumerator u v g ^ 2 : ℕ) (-((v ^ g) ^ 2 : ℕ) : ℤ) k := by
  obtain ⟨r, s, hr, hs⟩ := normMinusOne_root_pair u v
  have hs' : r ^ g * s ^ g = -((v : ℝ) ^ g) ^ 2 := by
    rw [← mul_pow, hs, hg.neg_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 g]
  have hsum := negativeTraceNumerator_root_pair hr hs g
  have hnorm : r * s ≠ 0 := by
    rw [hs]
    exact neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hv.ne'))
  have hvI : (-(v ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (pow_pos hv 2).ne')
  have hvG : (-((v ^ g) ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (pow_pos (pow_pos hv g) 2).ne')
  have hratio : algebraMap ℚ ℝ ((((u ^ 2 : ℕ) : ℤ) : ℚ) / (((-(v ^ 2 : ℕ) : ℤ)) : ℚ)) =
      (r + s) ^ 2 / (r * s) := by
    norm_cast
    simp [hr, hs, Rat.divInt_eq_div]
  have hratioG :
      algebraMap ℚ ℝ ((((negativeTraceNumerator u v g ^ 2 : ℕ) : ℤ) : ℚ) /
        (((-((v ^ g) ^ 2 : ℕ) : ℤ)) : ℚ)) = (r ^ g + s ^ g) ^ 2 / (r ^ g * s ^ g) := by
    norm_cast
    simp [← hsum, hs', Rat.divInt_eq_div]
  rw [negativeSquareSupport_eq_invariant hu hv]
  apply congrArg (fun d ↦ {p | primeSupport d p})
  apply (algebraMap ℚ ℝ).injective
  rw [invariantDiscriminant_pair _ _ hvI r s (left_ne_zero_of_mul hnorm)
    (right_ne_zero_of_mul hnorm) hratio, invariantDiscriminant_pair _ _ hvG (r ^ g) (s ^ g)
    (pow_ne_zero _ (left_ne_zero_of_mul hnorm)) (pow_ne_zero _ (right_ne_zero_of_mul hnorm)) hratioG]
  simp only [← pow_mul, Nat.mul_comm k g]

/-- The odd-source cubic collision on a negative square-norm orbit occurs only at
the first index of the golden-ratio orbit. -/
theorem negativeSquareSupport_odd_eq_triple_iff {u v g : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hg : Odd g) :
    negativeSquareSupport u v g = negativeSquareSupport u v (g * 3) ↔
      g = 1 ∧ u = 1 ∧ v = 1 := by
  let a := negativeTraceNumerator u v g
  let b := v ^ g
  have hg0 : 0 < g := by obtain ⟨k, hk⟩ := hg; omega
  have ha : 0 < a := negativeTraceNumerator_pos hu hv g
  have hb : 0 < b := pow_pos hv g
  have hab : a.Coprime b := negativeTraceNumerator_coprime hc hg0
  constructor
  · intro heq
    have h1 := negativeSquareSupport_reindex_odd hu hv hg 1
    have h3 := negativeSquareSupport_reindex_odd hu hv hg 3
    rw [one_mul] at h1
    rw [mul_comm 3 g] at h3
    rw [h1, h3] at heq
    let J := a ^ 2 + 4 * b ^ 2
    let y := a ^ 2 + b ^ 2
    have hJ : J = y + 3 * b ^ 2 := by dsimp [J, y]; ring
    have hY : 0 < y := by dsimp [y]; positivity
    have hy4 : ¬ 4 ∣ y := by
      have hmod (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
        rw [pow_two, Nat.mul_mod]
        have hx := Nat.mod_lt x (by decide : 0 < 4)
        generalize x % 4 = q at hx ⊢
        interval_cases q <;> decide
      intro h
      have hm := Nat.dvd_iff_mod_eq_zero.mp h
      dsimp [y] at hm
      rw [Nat.add_mod] at hm
      rcases hmod a with h | h <;> rcases hmod b with h' | h' <;>
        norm_num [h, h'] at hm
      have h2a := (show Nat.Prime 2 by decide).dvd_of_dvd_pow (show 2 ∣ a ^ 2 by omega)
      have h2b := (show Nat.Prime 2 by decide).dvd_of_dvd_pow (show 2 ∣ b ^ 2 by omega)
      have hcop := Nat.dvd_gcd h2a h2b
      simp [hab.gcd_eq_one] at hcop
    have hprime {p : ℕ} (hp : p.Prime) (hpy : p ∣ y) : p = 2 := by
      by_contra hp2
      obtain ⟨f1, f3⟩ := negativeSquare_three_support_formulas (p := p) hb hab
      change (_ ↔ p.Prime ∧ (if p = 2 then 8 ∣ J else p ∣ J)) at f1
      change (_ ↔ p.Prime ∧ (if p = 2 then 8 ∣ J * y ^ 2 else p ∣ J * y ^ 2)) at f3
      have hpJ : p ∣ J := by
        have hdiv : p ∣ J * y ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy (by decide : 2 ≠ 0)) J
        have hmem := f3.mpr ⟨hp, by simpa only [ite_eq_right hp2] using hdiv⟩
        rw [← heq] at hmem
        simpa only [ite_eq_right hp2] using (f1.mp hmem).2
      have hp3 : p ∣ 3 := by
        have hd := Nat.dvd_sub hpJ hpy
        rw [hJ, Nat.add_sub_cancel_left] at hd
        refine (hp.dvd_mul.mp hd).resolve_right ?_
        intro hpB
        have hpb := hp.dvd_of_dvd_pow hpB
        have hpa₂ : p ∣ a ^ 2 := by
          convert Nat.dvd_sub hpy hpB using 1
          dsimp [y]
          omega
        have hcop := Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa₂) hpb
        exact hp.not_dvd_one (hab.gcd_eq_one ▸ hcop)
      have hpEq := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p hp3 |>.resolve_left hp.ne_one
      subst p
      have haMod := Nat.mod_lt a (by decide : 0 < 3)
      have hbMod := Nat.mod_lt b (by decide : 0 < 3)
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hpy
      dsimp [y] at hmod
      rw [Nat.add_mod, Nat.pow_mod a 2 3, Nat.pow_mod b 2 3] at hmod
      interval_cases ha' : a % 3 <;> interval_cases hb' : b % 3 <;> norm_num at hmod
      have hcop := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr ha')
        (Nat.dvd_iff_mod_eq_zero.mpr hb')
      norm_num [hab.gcd_eq_one] at hcop
    have hpow : y = 2 ^ y.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hY.ne' hprime
    have hsmall : y ≤ 2 := by
      by_contra! h
      have he : 2 ≤ y.primeFactorsList.length := by
        by_contra! hh
        generalize y.primeFactorsList.length = n at hpow hh
        interval_cases n <;> simp_all
      exact hy4 (hpow ▸ Nat.pow_dvd_pow 2 he)
    have hsmall' := (negativeSquare_cubic_test ha hb hab).mp
      ⟨0, Or.inr (by dsimp [y] at hsmall; norm_num; nlinarith)⟩
    have hg1 : g = 1 := by
      by_contra hg1
      have hg3 : 3 ≤ g := by obtain ⟨n, hn⟩ := hg; omega
      have hfour := negativeTraceNumerator_ge_four hu hv hg3
      change 4 ≤ a at hfour
      omega
    subst g
    exact ⟨rfl, by simpa [a, negativeTraceNumerator] using hsmall'.1, by simpa [b] using hsmall'.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact (goldenRatio_support 1 (by decide)).trans (goldenRatio_support 3 (by decide)).symm


end LSE
