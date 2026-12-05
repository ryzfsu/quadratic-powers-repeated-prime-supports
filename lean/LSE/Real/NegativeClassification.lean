/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Real.PositiveClassification

@[expose] public section

set_option warningAsError true

namespace LSE


private theorem negativeReal_support_small {A v p : ℕ} (hv : 0 < v)
    (hc : A.Coprime v) :
    let J := A + 4 * v
    let y := A + v
    (p ∈ invariantSupport A (-(v : ℤ)) 1 ↔ p.Prime ∧ (if p = 2 then 8 ∣ J else p ∣ J)) ∧
    (p ∈ invariantSupport A (-(v : ℤ)) 2 ↔ p.Prime ∧ (if p = 2 then 8 ∣ J * A else p ∣ J * A)) ∧
    (p ∈ invariantSupport A (-(v : ℤ)) 3 ↔ p.Prime ∧ (if p = 2 then 8 ∣ J * y ^ 2 else p ∣ J * y ^ 2)) := by
  let J := A + 4 * v
  let y := A + v
  have hB : (-(v : ℤ)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hv.ne')
  have hJ : J.Coprime v := ((Nat.coprime_add_mul_right_right v A 4).mpr hc.symm).symm
  have hy : y.Coprime v := (Nat.coprime_add_self_right.mpr hc.symm).symm
  have h1 : invariantDiscriminant A (-(v : ℤ)) 1 = (J : ℚ) / (4 * (v : ℚ)) := by
    rw [invariantDiscriminant_one _ _ hB]
    push_cast [J]
    ring
  have h2 : invariantDiscriminant A (-(v : ℤ)) 2 =
      -((J * A : ℕ) : ℚ) / (4 * ((v ^ 2 : ℕ) : ℚ)) := by
    rw [invariantDiscriminant_two _ _ hB]
    push_cast [J]
    ring
  have h3 : invariantDiscriminant A (-(v : ℤ)) 3 =
      ((J * y ^ 2 : ℕ) : ℚ) / (4 * ((v ^ 3 : ℕ) : ℚ)) := by
    rw [invariantDiscriminant_three _ _ hB]
    push_cast [J, y]
    ring
  simp only [invariantSupport, Set.mem_ofPred_eq, h1, h2, h3]
  have hneg (r : ℚ) : primeSupport r p ↔ primeSupport (-r) p := by
    simp [primeSupport]
  refine ⟨?_, primeSupport_quarter_fraction (pow_pos hv 2) ((hJ.mul_left hc).pow_right 2), ?_⟩
  · rw [hneg, ← neg_div]
    exact primeSupport_quarter_fraction hv hJ
  · rw [hneg, ← neg_div]
    exact primeSupport_quarter_fraction (pow_pos hv 3) ((hJ.mul_left (hy.pow_left 2)).pow_right 3)

private theorem odd_prime_dvd_four {p : ℕ} (hp : p.Prime) (hd : p ∣ 4) : p = 2 :=
  ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd))).resolve_left hp.ne_one

/-- At the first index, doubling preserves negative real support exactly at numerators one, two and four. -/
theorem negativeReal_support_one_eq_two_iff {A v : ℕ} (hA : 0 < A) (hv : 0 < v)
    (hc : A.Coprime v) :
    invariantSupport A (-(v : ℤ)) 1 = invariantSupport A (-(v : ℤ)) 2 ↔
      A = 1 ∨ A = 2 ∨ A = 4 := by
  let J := A + 4 * v
  constructor
  · intro h
    have only_two {p : ℕ} (hp : p.Prime) (hd : p ∣ A) : p = 2 := by
      by_contra hp2
      obtain ⟨h1, h2, _⟩ := negativeReal_support_small (p := p) hv hc
      have hm2 := h2.mpr ⟨hp, by simpa only [ite_eq_right hp2] using dvd_mul_of_dvd_right hd J⟩
      have hpJ : p ∣ J := by simpa only [ite_eq_right hp2] using (h1.mp (h ▸ hm2)).2
      have h4v : p ∣ 4 * v := by simpa [J] using Nat.dvd_sub hpJ hd
      rcases hp.dvd_mul.mp h4v with h4 | hV
      · exact hp2 (odd_prime_dvd_four hp h4)
      · exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hV)
    have h8 : ¬8 ∣ A := by
      intro h8A
      have h2A := dvd_trans (by decide : 2 ∣ 8) h8A
      have hvodd : ¬2 ∣ v := fun h2v ↦ Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h2A h2v)
      obtain ⟨h1, h2, _⟩ := negativeReal_support_small (p := 2) hv hc
      have hm2 := h2.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_right h8A J⟩
      have h8J : 8 ∣ J := (h1.mp (h ▸ hm2)).2
      have h8v : 8 ∣ 4 * v := by simpa [J] using Nat.dvd_sub h8J h8A
      exact hvodd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h8v)
    obtain ⟨e, he⟩ : ∃ e : ℕ, A = 2 ^ e :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hA.ne' only_two⟩
    have hes : e < 3 := by
      by_contra! hl
      exact h8 (he ▸ Nat.pow_dvd_pow 2 hl)
    interval_cases e <;> norm_num at he ⊢ <;> omega
  · intro hsmall
    have hdyadic : (8 ∣ J) ↔ 8 ∣ J * A := by
      rcases hsmall with h | h | h
      · simp [h]
      · have hvodd : v % 2 = 1 := by
          have h2A : 2 ∣ A := by omega
          have hn : ¬2 ∣ v := fun hd ↦ Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h2A hd)
          omega
        dsimp [J]
        rw [h]
        omega
      · have h2A : 2 ∣ A := by omega
        have hn : ¬2 ∣ v := fun hd ↦ Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h2A hd)
        have hJ : 8 ∣ J := by dsimp [J]; omega
        exact ⟨fun _ ↦ dvd_mul_of_dvd_left hJ _, fun _ ↦ hJ⟩
    ext p
    obtain ⟨h1, h2, _⟩ := negativeReal_support_small (p := p) hv hc
    rw [h1, h2]
    refine and_congr_right fun hp ↦ ?_
    by_cases hp2 : p = 2
    · subst p
      exact hdyadic
    · simp only [ite_eq_right hp2]
      refine ⟨fun h ↦ dvd_mul_of_dvd_left h _, fun h ↦ (hp.dvd_mul.mp h).resolve_right ?_⟩
      intro hpA
      rcases hsmall with h | h | h
      · exact hp.not_dvd_one (h ▸ hpA)
      · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (h ▸ hpA)).resolve_left hp.ne_one)
      · exact hp2 (odd_prime_dvd_four hp (h ▸ hpA))

private theorem negativeReal_tripling_dyadic {A v : ℕ} (hc : A.Coprime v) :
    ((8 ∣ A + 4 * v) ↔ 8 ∣ (A + 4 * v) * (A + v) ^ 2) ↔ ¬4 ∣ A + v := by
  have hfinite : ∀ a b : Fin 8, ¬(2 ∣ a.val ∧ 2 ∣ b.val) →
      (((a.val + 4 * b.val) % 8 = 0 ↔
        ((a.val + 4 * b.val) * (a.val + b.val) ^ 2) % 8 = 0) ↔
        ¬ (a.val + b.val) % 4 = 0) := by decide +kernel
  let a : Fin 8 := ⟨A % 8, Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨v % 8, Nat.mod_lt _ (by decide)⟩
  have hcop : ¬(2 ∣ a.val ∧ 2 ∣ b.val) := by
    rintro ⟨ha, hb⟩
    have h2A : 2 ∣ A := by dsimp [a] at ha; omega
    have h2v : 2 ∣ v := by dsimp [b] at hb; omega
    exact Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h2A h2v)
  have h1 : (A + 4 * v) % 8 = (a.val + 4 * b.val) % 8 := by dsimp [a, b]; omega
  have hsum : (A + v) % 8 = (a.val + b.val) % 8 := by dsimp [a, b]; omega
  have h2 : ((A + 4 * v) * (A + v) ^ 2) % 8 =
      ((a.val + 4 * b.val) * (a.val + b.val) ^ 2) % 8 := by
    rw [Nat.mul_mod (A + 4 * v) ((A + v) ^ 2), Nat.pow_mod (A + v) 2 8, h1, hsum,
      ← Nat.pow_mod, ← Nat.mul_mod]
  have h3 : (A + v) % 4 = (a.val + b.val) % 4 := by dsimp [a, b]; omega
  simp only [Nat.dvd_iff_mod_eq_zero, h1, h2, h3]
  exact hfinite a b hcop

/-- The first negative real tripling step has the exact cubic-factor criterion. -/
theorem negativeReal_support_one_eq_three_iff {A v : ℕ} (_hA : 0 < A) (hv : 0 < v)
    (hc : A.Coprime v) :
    invariantSupport A (-(v : ℤ)) 1 = invariantSupport A (-(v : ℤ)) 3 ↔
      cubicFactor ((A : ℤ) + v) := by
  let J := A + 4 * v
  let y := A + v
  have hJy : J = y + 3 * v := by dsimp [J, y]; omega
  have hy : y.Coprime v := (Nat.coprime_add_self_right.mpr hc.symm).symm
  have hw (p : ℕ) (hp : p.Prime) (hpy : p ∣ y) (hpJ : p ∣ J) : p = 3 := by
    have h3v : p ∣ 3 * v := by rw [hJy] at hpJ; simpa using Nat.dvd_sub hpJ hpy
    rcases hp.dvd_mul.mp h3v with h3 | hV
    · exact ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
    · exact (hp.not_dvd_one (hy.gcd_eq_one ▸ Nat.dvd_gcd hpy hV)).elim
  constructor
  · intro h
    have h4 : ¬4 ∣ y := by
      apply (negativeReal_tripling_dyadic hc).mp
      obtain ⟨h1, _, h3⟩ := negativeReal_support_small (p := 2) hv hc
      have heq : (2 ∈ invariantSupport A (-(v : ℤ)) 1) ↔
          (2 ∈ invariantSupport A (-(v : ℤ)) 3) := h ▸ Iff.rfl
      rwa [h1, h3, and_iff_right Nat.prime_two, and_iff_right Nat.prime_two] at heq
    have hprime {p : ℕ} (hp : p.Prime) (hpy : p ∣ y) (hp2 : p ≠ 2) : p = 3 := by
      obtain ⟨h1, _, h3⟩ := negativeReal_support_small (p := p) hv hc
      have hm3 := h3.mpr ⟨hp, by
        simpa only [ite_eq_right hp2] using dvd_mul_of_dvd_right (dvd_pow hpy (by decide : 2 ≠ 0)) J⟩
      have hpJ : p ∣ J := by simpa only [ite_eq_right hp2] using (h1.mp (h ▸ hm3)).2
      exact hw p hp hpy hpJ
    obtain ⟨e, he | he⟩ := three_power_or_twice (show y ≠ 0 by omega) h4 hprime
    · exact ⟨e, Or.inl (by exact_mod_cast he)⟩
    · exact ⟨e, Or.inr (by exact_mod_cast he)⟩
  · rintro ⟨e, h | h⟩
    all_goals
      have he : y = 3 ^ e ∨ y = 2 * 3 ^ e := by
        first | exact Or.inl (by exact_mod_cast h) | exact Or.inr (by exact_mod_cast h)
      have htwo : ¬2 ∣ 3 ^ e :=
        Nat.prime_two.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 2 3).pow_right e)
      have h4 : ¬4 ∣ y := by
        rcases he with he | he
        · rw [he]
          exact fun hd ↦ htwo (dvd_trans (by decide : 2 ∣ 4) hd)
        · rw [he]
          exact fun hd ↦ htwo (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
      ext p
      obtain ⟨h1, _, h3⟩ := negativeReal_support_small (p := p) hv hc
      rw [h1, h3]
      refine and_congr_right fun hp ↦ ?_
      by_cases hp2 : p = 2
      · subst p
        exact (negativeReal_tripling_dyadic hc).mpr h4
      · simp only [ite_eq_right hp2]
        refine ⟨fun hh ↦ dvd_mul_of_dvd_left hh _, fun hh ↦ ?_⟩
        rcases hp.dvd_mul.mp hh with hJ | hyy
        · exact hJ
        · have hpy : p ∣ y := hp.dvd_of_dvd_pow hyy
          have hpow : p ∣ 3 ^ e := by
            rcases he with he | he
            · rwa [he] at hpy
            · rw [he] at hpy
              exact (hp.dvd_mul.mp hpy).resolve_left
                (fun hd ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one))
          have hp3 := hp.dvd_of_dvd_pow hpow
          change p ∣ J
          rw [hJy]
          exact dvd_add hpy (dvd_mul_of_dvd_left hp3 v)

private theorem integer_coprime_negative {A v : ℕ} (hc : A.Coprime v) :
    IsCoprime (A : ℤ) (-(v : ℤ)) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  simpa only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast] using hc

private theorem not_both_three_dvd_negative {a b : ℤ} (hc : IsCoprime a b) :
    ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) := by
  rintro ⟨ha, hb⟩
  obtain ⟨x, y, h⟩ := hc
  have hthree : (3 : ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
  norm_num at hthree

private theorem scaledTracePolynomial_step {x b : ℤ} (hb : 0 < b) (hx : 2 * b < x) (n : ℕ) :
    0 ≤ scaledTracePolynomial x b n ∧ b * scaledTracePolynomial x b n ≤ scaledTracePolynomial x b (n + 1) := by
  induction n with
  | zero => norm_num [scaledTracePolynomial]; omega
  | succ n ih =>
    obtain ⟨hn, hstep⟩ := ih
    have hpos := (mul_nonneg hb.le hn).trans hstep
    refine ⟨hpos, ?_⟩
    rw [scaledTracePolynomial]
    have hp := mul_nonneg (sub_nonneg.mpr hx.le) hpos
    have hq := mul_nonneg hb.le (sub_nonneg.mpr hstep)
    nlinarith

private theorem scaledTracePolynomial_power_le {x b : ℤ} (hb : 0 < b) (hx : 2 * b < x)
    (m k : ℕ) : b ^ k * scaledTracePolynomial x b m ≤ scaledTracePolynomial x b (m + k) := by
  induction k with
  | zero => simp
  | succ k hk =>
    calc
      _ = b * (b ^ k * scaledTracePolynomial x b m) := by rw [pow_succ]; ring
      _ ≤ b * scaledTracePolynomial x b (m + k) := mul_le_mul_of_nonneg_left hk hb.le
      _ ≤ _ := (scaledTracePolynomial_step hb hx (m + k)).2

private theorem negative_poweredNumerator_formula (a v : ℤ) (n : ℕ) :
    poweredNumerator a (-v) n =
      scaledTracePolynomial (a + 2 * v) v n + 2 * (-v) ^ n := by
  unfold poweredNumerator
  have h : scaledTracePolynomial (a - 2 * -v) (-v) n =
      scaledTracePolynomial (a + 2 * v) v n := by
    rw [show a - 2 * -v = a + 2 * v by ring]
    induction n using Nat.twoStepInduction with
    | zero => simp [scaledTracePolynomial]
    | one => simp [scaledTracePolynomial]
    | more n h0 h1 => rw [scaledTracePolynomial, scaledTracePolynomial, h0, h1, neg_sq]
  rw [h]

private theorem negative_poweredNumerator_lower {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    {n : ℕ} (hn : 0 < n) :
    a ≤ scaledTracePolynomial (a + 2 * v) v n - 2 * v ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
  have h := scaledTracePolynomial_power_le hv (show 2 * v < a + 2 * v by omega) 1 k
  rw [scaledTracePolynomial] at h
  have hv1 : 1 ≤ v ^ k := one_le_pow₀ (by omega)
  have hm := mul_le_mul_of_nonneg_right hv1 ha.le
  rw [pow_add, pow_one v]
  nlinarith

private theorem negative_poweredNumerator_odd_lower {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    a * (a + 3 * v) ^ 2 ≤ poweredNumerator a (-v) n := by
  obtain ⟨k, hk⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  have h := scaledTracePolynomial_power_le hv (show 2 * v < a + 2 * v by omega) 3 k
  have h3 : scaledTracePolynomial (a + 2 * v) v 3 = a * (a + 3 * v) ^ 2 + 2 * v ^ 3 := by
    norm_num [scaledTracePolynomial]
    ring
  rw [h3] at h
  have hv1 : 1 ≤ v ^ k := one_le_pow₀ (by omega)
  have hm := mul_le_mul_of_nonneg_right hv1
    (mul_nonneg ha.le (sq_nonneg (a + 3 * v)))
  rw [negative_poweredNumerator_formula, ho.neg_pow, hk, pow_add]
  nlinarith

private theorem negative_poweredNumerator_pos {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    {n : ℕ} (hn : 0 < n) :
    0 < poweredNumerator a (-v) n := by
  have h := negative_poweredNumerator_lower ha hv hn
  rw [negative_poweredNumerator_formula]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow]
    have hp : 0 ≤ v ^ n := pow_nonneg hv.le n
    linarith
  · rw [ho.neg_pow]
    linarith

private theorem negative_odd_poweredNumerator_gt_four {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    {n : ℕ} (hn : 1 < n) (ho : Odd n) : 4 < poweredNumerator a (-v) n := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := ho; omega
  have h := negative_poweredNumerator_odd_lower ha hv hn3 ho
  have hx : 4 ≤ a + 3 * v := by omega
  have hs : 16 ≤ (a + 3 * v) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hs ha.le
  nlinarith

private theorem no_cubicFactor_negative_odd {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    (hc : IsCoprime a (-v)) {n : ℕ} (hn : 1 < n) (hnmod : n % 6 = 1 ∨ n % 6 = 5) :
    ¬ cubicFactor (poweredNumerator a (-v) n - (-v) ^ n) := by
  have hn3 : n % 3 ≠ 0 := by omega
  have hn2 : 3 ≤ n := by omega
  have ho : Odd n := ⟨n / 2, by omega⟩
  let Q := traceQuotient (a - 2 * -v) (-(-v)) (-v) n
  have hQ3 : ¬ (3 : ℤ) ∣ Q :=
    traceQuotient_three_not_dvd (not_both_three_dvd_negative hc) hnmod
  have hfactor : poweredNumerator a (-v) n - (-v) ^ n = (a + v) * Q := by
    have hP : scaledTracePolynomial (-(-v)) (-v) n = -((-v) ^ n) := by
      rw [scaledTracePolynomial_eq_mul _ _ (-1) (by ring) n, tracePolynomial_neg_one n hn3]
      ring
    have hf := traceQuotient_identity (a - 2 * -v) (-(-v)) (-v) n
    rw [hP] at hf
    unfold poweredNumerator Q
    linear_combination -hf
  have hQ : 2 < Q := by
    have hpow := negative_poweredNumerator_odd_lower ha hv hn2 ho
    have hfac : 0 ≤ a + v := by omega
    have hfour : 4 ≤ a + 3 * v := by omega
    have hsq : 4 * (a + 3 * v) ≤ (a + 3 * v) ^ 2 := by nlinarith
    have ha1 : 1 ≤ a := by omega
    have hsize := (mul_le_mul_of_nonneg_right ha1 (sq_nonneg (a + 3 * v)))
    have hvp : 0 ≤ v ^ n := pow_nonneg hv.le n
    rw [ho.neg_pow] at hfactor
    by_contra! hq
    have hupper := mul_le_mul_of_nonneg_left hq hfac
    nlinarith
  rintro ⟨e, he | he⟩
  · have hd : Q.natAbs ∣ 3 ^ e := by
      have hd : Q ∣ (3 : ℤ) ^ e := (hfactor ▸ he) ▸ dvd_mul_left _ _
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hcop : Q.natAbs.Coprime (3 ^ e) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hd ↦ hQ3 (Int.natCast_dvd.mpr hd))).pow_left e).symm
    have h₁ := hcop.eq_one_of_dvd hd
    omega
  · have hd : Q.natAbs ∣ 2 * 3 ^ e := by
      have hd : Q ∣ 2 * (3 : ℤ) ^ e := (hfactor ▸ he) ▸ dvd_mul_left _ _
      have hh := Int.natAbs_dvd_natAbs.mpr hd
      simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide,
        show (3 : ℤ).natAbs = 3 by decide] using hh
    have hcop : Q.natAbs.Coprime (3 ^ e) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hd ↦ hQ3 (Int.natCast_dvd.mpr hd))).pow_left e).symm
    have h₂ := Nat.le_of_dvd (by decide : 0 < 2) (hcop.dvd_of_dvd_mul_right hd)
    omega

/-- No odd negative real source greater than one has a cubic collision factor. -/
theorem no_cubicFactor_negative_odd_power {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    (hc : IsCoprime a (-v)) {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    ¬ cubicFactor (poweredNumerator a (-v) n - (-v) ^ n) := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    have hm : 0 < m := by omega
    have hom : Odd m := by obtain ⟨k, hk⟩ := ho; exact ⟨m / 2, by omega⟩
    have hpow : (-v) ^ m < 0 := by rw [hom.neg_pow]; exact neg_neg_of_pos (pow_pos hv m)
    have hpos := negative_poweredNumerator_pos ha hv hm
    rw [poweredNumerator_three_mul (neg_ne_zero.mpr hv.ne'), mul_comm 3 m, pow_mul]
    exact no_cubicFactor_three_pullback hpos hpow.ne (by linarith)
      (not_both_three_dvd_negative (poweredNumerator_coprime hc hm))
  · obtain ⟨k, hk⟩ := ho
    exact no_cubicFactor_negative_odd ha hv hc hn (by omega)

/-- For primitive negative real parameters, a prime step at least five can
preserve the initial support only at five on the golden-ratio orbit. -/
theorem negativeReal_support_one_eq_largePrime_iff {A v p : ℕ} (hA : 0 < A) (hv : 0 < v)
    (hc : A.Coprime v) (hp : p.Prime) (hp5 : 5 ≤ p) :
    invariantSupport A (-(v : ℤ)) 1 = invariantSupport A (-(v : ℤ)) p ↔
      p = 5 ∧ A = 1 ∧ v = 1 := by
  let a : ℤ := A
  let b : ℤ := v
  have ha : 1 ≤ a := by
    have h : 0 < (A : ℤ) := by exact_mod_cast hA
    change 1 ≤ (A : ℤ)
    omega
  have hb : 1 ≤ b := by
    have h : 0 < (v : ℤ) := by exact_mod_cast hv
    change 1 ≤ (v : ℤ)
    omega
  let L := oddLehmer a (-b)
  have hLrec (m : ℕ) : L (m + 2) = (a + 2 * b) * L (m + 1) - b ^ 2 * L m := by
    dsimp [L]
    rw [oddLehmer, neg_sq]
    ring
  have hLtwo : L 2 = a ^ 2 + 3 * a * b + b ^ 2 := by
    dsimp [L]
    norm_num [oddLehmer]
    ring
  have hbase : 5 ≤ L 2 := by
    rw [hLtwo]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hL (m : ℕ) : 3 * (m : ℤ) + 2 ≤ L (m + 1) ∧ 3 ≤ L (m + 2) - b * L (m + 1) := by
    induction m with
    | zero =>
      have h1 : L 1 = a + b := by simp [L, oddLehmer]
      rw [Nat.zero_add, Nat.zero_add, h1, hLtwo]
      push_cast
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    | succ m ih =>
      have hpos : 0 ≤ L (m + 1) := by omega
      have hbmul := mul_nonneg (sub_nonneg.mpr hb) hpos
      have hnext : 0 ≤ L (m + 2) := by linarith [ih.2]
      constructor
      · push_cast
        linarith [ih.1, ih.2]
      · change 3 ≤ L (m + 3) - b * L (m + 2)
        rw [show m + 3 = (m + 1) + 2 by omega, hLrec]
        have hD := mul_nonneg (sub_nonneg.mpr hb)
          (show 0 ≤ L (m + 2) - b * L (m + 1) by linarith [ih.2])
        have hApos := mul_nonneg (show 0 ≤ a by omega) hnext
        linarith [ih.2, hD, hApos]
  constructor
  · intro he
    obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
    rw [invariantSupport_eq_traceSupport, invariantSupport_eq_traceSupport] at he
    have hvz : (-b) ≠ 0 := by omega
    have habs : a.natAbs.Coprime (-b).natAbs := by
      simpa only [a, b, Int.natAbs_neg, Int.natAbs_natCast] using hc
    have h := oddLehmer_natAbs_of_traceSupport_eq hvz habs m hp hp5 he.symm
    have hm : 2 ≤ m := by omega
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hsize := (hL k).1
    change (L m).natAbs = 1 ∨ (L m).natAbs = 2 * m + 1 at h
    have hpos : 0 ≤ L m := by rw [hk]; omega
    have hab := Int.natAbs_of_nonneg hpos
    have hs : L m = 1 ∨ L m = 2 * (m : ℤ) + 1 := by
      rcases h with h | h
      · exact Or.inl (by omega)
      · right; exact_mod_cast (hab.symm.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) h))
    have hm2 : m = 2 := by
      by_contra hn
      rw [hk] at hs
      push_cast at hs
      omega
    have hv5 : L 2 = 5 := by
      rw [hm2] at hs
      norm_num at hs
      omega
    rw [hLtwo] at hv5
    have hcross : 1 ≤ a * b := by
      have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
      linarith
    have hasq : 1 ≤ a ^ 2 := by nlinarith
    have hbsq : 1 ≤ b ^ 2 := by nlinarith
    have hap : a = 1 := by nlinarith
    have hbp : b = 1 := by nlinarith
    change (A : ℤ) = 1 at hap
    change (v : ℤ) = 1 at hbp
    exact ⟨by omega, by exact_mod_cast hap, by exact_mod_cast hbp⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [invariantSupport_eq_traceSupport, invariantSupport_eq_traceSupport]
    norm_num only [Int.cast_natCast, Nat.cast_one, Int.cast_neg, div_neg, div_one]
    change traceSupport (-3 : ℚ) 1 = traceSupport (-3 : ℚ) 5
    have h₁ : ((2 - tracePolynomial (-3 : ℚ) 1) / 4).num.natAbs = 5 := by decide +kernel
    have h₅ : ((2 - tracePolynomial (-3 : ℚ) 5) / 4).num.natAbs = 5 ^ 3 := by decide +kernel
    ext q
    simp only [traceSupport, Set.mem_ofPred_eq, primeSupport, h₁, h₅]
    exact and_congr_right fun hq ↦ ⟨fun h ↦ dvd_pow h (by decide), hq.dvd_of_dvd_pow⟩

private theorem negativeReal_reindex {A v : ℕ} (hv : 0 < v) (k g : ℕ) :
    invariantSupport A (-(v : ℤ)) (k * g) =
      invariantSupport (poweredNumerator (A : ℤ) (-(v : ℤ)) g) ((-(v : ℤ)) ^ g) k := by
  have hv' : (-(v : ℤ)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hv.ne')
  rw [invariantSupport_eq_traceSupport, invariantSupport_eq_traceSupport, traceSupport_poweredNumerator hv']
  push_cast
  rfl

private theorem negativeReal_even_reindex {A v : ℕ} (hv : 0 < v) (k : ℕ) :
    invariantSupport A (-(v : ℤ)) (k * 2) =
      invariantSupport ((A + 2 * v) ^ 2 : ℕ) (v ^ 2 : ℕ) k := by
  have hv' : (-(v : ℤ)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hv.ne')
  rw [negativeReal_reindex hv, show (2 : ℕ) = 2 * 1 by decide,
    poweredNumerator_two_mul hv', pow_one]
  have hbase : poweredNumerator (A : ℤ) (-(v : ℤ)) 1 = A := by
    simp only [poweredNumerator, scaledTracePolynomial, pow_one]
    ring
  rw [hbase]
  push_cast
  rw [neg_sq, show (A : ℤ) - 2 * -↑v = (A : ℤ) + 2 * ↑v by ring]

private theorem negativeReal_prime_step_ne_of_gt_one {A v g p : ℕ} (hA : 0 < A) (hv : 0 < v)
    (hc : A.Coprime v) (hg : 1 < g) (hp : p.Prime) :
    invariantSupport A (-(v : ℤ)) g ≠ invariantSupport A (-(v : ℤ)) (p * g) := by
  rcases Nat.even_or_odd g with he | ho
  · obtain ⟨m, hm⟩ := he
    have hgm : g = m * 2 := by omega
    rw [hgm, ← mul_assoc, negativeReal_even_reindex hv, negativeReal_even_reindex hv]
    exact positiveReal_square_support_ne_prime_step hv (by omega) (by omega) hp
  · let a := poweredNumerator (A : ℤ) (-(v : ℤ)) g
    let b := (v : ℤ) ^ g
    have hA' : 0 < (A : ℤ) := by exact_mod_cast hA
    have hv' : 0 < (v : ℤ) := by exact_mod_cast hv
    have hapos := negative_odd_poweredNumerator_gt_four hA' hv' hg ho
    have hbpos : 0 < b := pow_pos hv' _
    have hcasta : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
    have hcastb : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hbpos.le
    have hcop := Int.isCoprime_iff_gcd_eq_one.mp
      (poweredNumerator_coprime (integer_coprime_negative hc) (show 0 < g by omega))
    change a.natAbs.Coprime (((-(v : ℤ)) ^ g).natAbs) at hcop
    rw [ho.neg_pow, Int.natAbs_neg] at hcop
    have ha : 0 < a.natAbs := by omega
    have hb : 0 < b.natAbs := by omega
    have hreindex (n : ℕ) :
        invariantSupport A (-(v : ℤ)) (n * g) = invariantSupport a.natAbs (-(b.natAbs : ℤ)) n := by
      rw [negativeReal_reindex hv, ho.neg_pow, hcasta, hcastb]
    have h1 := hreindex 1
    rw [one_mul] at h1
    rw [h1, hreindex p]
    intro hs
    by_cases hp5 : 5 ≤ p
    · have h := (negativeReal_support_one_eq_largePrime_iff ha hb hcop hp hp5).mp hs
      omega
    · have hp23 : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le
        interval_cases p <;> norm_num at hp <;> decide
      rcases hp23 with rfl | rfl
      · have h := (negativeReal_support_one_eq_two_iff ha hb hcop).mp hs
        omega
      · have h := (negativeReal_support_one_eq_three_iff ha hb hcop).mp hs
        rw [hcasta, hcastb] at h
        apply no_cubicFactor_negative_odd_power hA' hv' (integer_coprime_negative hc) hg ho
        rw [ho.neg_pow]
        simpa only [sub_neg_eq_add] using h

/-- The complete initial fiber for an arbitrary negative norm. -/
def negativeRealFirstFiber (A v : ℕ) : Set ℕ :=
  {k | k = 1 ∨ (k = 2 ∧ (A = 1 ∨ A = 2 ∨ A = 4)) ∨
    (k = 3 ∧ cubicFactor ((A : ℤ) + v)) ∨ (k = 5 ∧ A = 1 ∧ v = 1)}

/-- Membership in the complete initial fiber at every positive index. -/
theorem negativeReal_support_one_eq_iff {A v j : ℕ} (hA : 0 < A) (hv : 0 < v)
    (hAv : A.Coprime v) (hj : 0 < j) :
    invariantSupport A (-(v : ℤ)) 1 = invariantSupport A (-(v : ℤ)) j ↔
      j ∈ negativeRealFirstFiber A v := by
  let S := invariantSupport A (-(v : ℤ))
  let x : ℚ := (A : ℚ) / (-(v : ℚ)) - 2
  have hS (k : ℕ) : S k = traceSupport x k := by
    change invariantSupport A (-(v : ℤ)) k = traceSupport x k
    rw [invariantSupport_eq_traceSupport]
    simp [x]
  have hmono (a b : ℕ) (_ha : 0 < a) (hab : a ∣ b) : S a ⊆ S b := by
    rw [hS, hS]
    exact traceSupport_mono x hab
  constructor
  · intro he
    by_cases hj1 : j = 1
    · exact Or.inl hj1
    have he' : S 1 = S (1 * j) := by simpa only [one_mul] using he
    have hp := support_relative_index_prime hmono (g := 1) (k := j) (by decide)
      (by omega) he' (fun t p ht hp _ ↦ by
        rw [one_mul, mul_comm t p]
        exact negativeReal_prime_step_ne_of_gt_one hA hv hAv ht hp)
    by_cases hj5 : 5 ≤ j
    · exact Or.inr (Or.inr (Or.inr ((negativeReal_support_one_eq_largePrime_iff hA hv hAv hp hj5).mp he)))
    · have hj23 : j = 2 ∨ j = 3 := by
        have h2 := hp.two_le
        interval_cases j <;> norm_num at hp <;> decide
      rcases hj23 with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, (negativeReal_support_one_eq_two_iff hA hv hAv).mp he⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, (negativeReal_support_one_eq_three_iff hA hv hAv).mp he⟩))
  · rintro (rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, hA1, hv1⟩)
    · rfl
    · exact (negativeReal_support_one_eq_two_iff hA hv hAv).mpr h
    · exact (negativeReal_support_one_eq_three_iff hA hv hAv).mpr h
    · exact (negativeReal_support_one_eq_largePrime_iff hA hv hAv (by decide) (by decide)).mpr
        ⟨rfl, hA1, hv1⟩

/-- The complete negative real collision classification at arbitrary positive indices. -/
theorem negativeReal_support_eq_iff {A v i j : ℕ} (hA : 0 < A) (hv : 0 < v)
    (hAv : A.Coprime v) (hi : 0 < i) (hj : 0 < j) :
    invariantSupport A (-(v : ℤ)) i = invariantSupport A (-(v : ℤ)) j ↔
      i = j ∨ (i ∈ negativeRealFirstFiber A v ∧ j ∈ negativeRealFirstFiber A v) := by
  let S := invariantSupport A (-(v : ℤ))
  let x : ℚ := (A : ℚ) / (-(v : ℚ)) - 2
  have hS (k : ℕ) : S k = traceSupport x k := by
    change invariantSupport A (-(v : ℤ)) k = traceSupport x k
    rw [invariantSupport_eq_traceSupport]
    simp [x]
  have hmono (a b : ℕ) (_ha : 0 < a) (hab : a ∣ b) : S a ⊆ S b := by
    rw [hS, hS]
    exact traceSupport_mono x hab
  constructor
  · intro he
    change S i = S j at he
    by_cases hij : i = j
    · exact Or.inl hij
    right
    let g := i.gcd j
    have hg : 0 < g := Nat.gcd_pos_of_pos_left j hi
    have hgi : S g = S i := by
      rw [hS, show g = i.gcd j by rfl, traceSupport_gcd, ← hS, ← hS, ← he, Set.inter_self]
    have hgj := hgi.trans he
    have hg1 : g = 1 := by
      by_contra! h
      have hgt : 1 < g := by omega
      have hforce (n : ℕ) (hn : 0 < n) (hd : g ∣ n) (he : S g = S n) : n = g := by
        obtain ⟨k, hk⟩ := hd
        have hkpos : 0 < k := by by_contra! hh; interval_cases k; simp_all
        by_cases hk1 : k = 1
        · simp [hk, hk1]
        · rw [hk] at he
          obtain ⟨t, p, hp, ht, _, _, hstep⟩ :=
            support_last_prime_step hmono hg (show 1 < k by omega) he
          have hgt' : 1 < g * t := by nlinarith
          exact (negativeReal_prime_step_ne_of_gt_one hA hv hAv hgt' hp
            (by simpa only [mul_comm p (g * t)] using hstep)).elim
      exact hij ((hforce i hi (Nat.gcd_dvd_left i j) hgi).trans
        (hforce j hj (Nat.gcd_dvd_right i j) hgj).symm)
    rw [hg1] at hgi hgj
    exact ⟨(negativeReal_support_one_eq_iff hA hv hAv hi).mp hgi,
      (negativeReal_support_one_eq_iff hA hv hAv hj).mp hgj⟩
  · rintro (rfl | ⟨hi', hj'⟩)
    · rfl
    · exact ((negativeReal_support_one_eq_iff hA hv hAv hi).mpr hi').symm.trans
        ((negativeReal_support_one_eq_iff hA hv hAv hj).mpr hj')

end LSE
