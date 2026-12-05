/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.Dyadic

@[expose] public section

set_option warningAsError true

namespace LSE

open Polynomial

theorem tracePolynomial_eq_chebyshev {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    tracePolynomial x n = (Chebyshev.C R (n : ℤ)).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n ih₀ ih₁ =>
    rw [tracePolynomial, ih₀, ih₁]
    push_cast
    rw [Chebyshev.C_add_two]
    simp

theorem tracePolynomial_mul {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    tracePolynomial x (m * n) = tracePolynomial (tracePolynomial x n) m := by
  simp only [tracePolynomial_eq_chebyshev, Nat.cast_mul, Chebyshev.C_mul, eval_comp]

/-- The primitive trace-to-norm numerator at a powered index. -/
def poweredNumerator (a b : ℤ) (n : ℕ) : ℤ :=
  scaledTracePolynomial (a - 2 * b) b n + 2 * b ^ n

theorem poweredNumerator_eq {a b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    (poweredNumerator a b n : ℚ) =
      (b : ℚ) ^ n * (tracePolynomial ((a : ℚ) / b - 2) n + 2) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [poweredNumerator, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hf (k : ℤ) : f k = (k : ℚ) := rfl
  change f (scaledTracePolynomial (a - 2 * b) b n) + 2 * (b : ℚ) ^ n = _
  rw [scaledTracePolynomial_map f]
  simp only [hf, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [scaledTracePolynomial_eq_mul _ _ ((a : ℚ) / b - 2) (by field_simp)]
  ring

theorem poweredNumerator_two_mul {a b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    poweredNumerator a b (2 * n) = (poweredNumerator a b n - 2 * b ^ n) ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [poweredNumerator_eq hb, poweredNumerator_eq hb, tracePolynomial_mul, pow_mul]
  simp only [tracePolynomial]
  ring

theorem poweredNumerator_three_mul {a b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    poweredNumerator a b (3 * n) =
      poweredNumerator a b n * (poweredNumerator a b n - 3 * b ^ n) ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [poweredNumerator_eq hb, poweredNumerator_eq hb, tracePolynomial_mul, pow_mul]
  simp only [tracePolynomial]
  ring

theorem poweredNumerator_modEq {a b : ℤ} (n : ℕ) :
    poweredNumerator a b (n + 1) ≡ a ^ (n + 1) [ZMOD b] := by
  have hbase : a - 2 * b ≡ a [ZMOD b] :=
    Int.modEq_iff_dvd.mpr ⟨2, by ring⟩
  have hzero {k : ℕ} (hk : k ≠ 0) (t : ℤ) : b ^ k * t ≡ 0 [ZMOD b] := by
    apply Int.modEq_iff_dvd.mpr
    simp only [zero_sub, dvd_neg]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hk) _
  have hscaled (n : ℕ) : scaledTracePolynomial (a - 2 * b) b (n + 1) ≡
      a ^ (n + 1) [ZMOD b] := by
    induction n with
    | zero => simpa [scaledTracePolynomial] using hbase
    | succ n ih =>
      rw [scaledTracePolynomial, show a ^ (n + 1 + 1) = a * a ^ (n + 1) by rw [pow_succ']]
      simpa only [sub_zero] using
        (hbase.mul ih).sub (hzero (by decide : 2 ≠ 0) (scaledTracePolynomial (a - 2 * b) b n))
  unfold poweredNumerator
  have hoff : 2 * b ^ (n + 1) ≡ 0 [ZMOD b] := by
    rw [mul_comm]
    exact hzero (by omega) _
  simpa only [add_zero] using (hscaled n).add hoff

theorem poweredNumerator_coprime {a b : ℤ} (hc : IsCoprime a b) {n : ℕ} (hn : 0 < n) :
    IsCoprime (poweredNumerator a b n) (b ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (poweredNumerator_modEq (a := a) (b := b) m).symm
  have heq : poweredNumerator a b (m + 1) = k * b + a ^ (m + 1) := by
    rw [mul_comm] at hk
    omega
  rw [heq]
  exact ((hc.pow_left (m := m + 1)).mul_add_right_left k).pow_right

theorem tracePolynomial_strictMono_positive {x : ℚ} (hx : 2 < x) :
    StrictMono (tracePolynomial x) := by
  have hstep (n : ℕ) : 2 ≤ tracePolynomial x n ∧ tracePolynomial x n < tracePolynomial x (n + 1) := by
    induction n with
    | zero => simpa [tracePolynomial] using hx
    | succ n ih =>
      have hpos : 0 ≤ tracePolynomial x (n + 1) := by linarith [ih.1, ih.2]
      have hmul := mul_nonneg (sub_nonneg.mpr hx.le) hpos
      refine ⟨ih.1.trans ih.2.le, ?_⟩
      change tracePolynomial x (n + 1) < tracePolynomial x (n + 2)
      rw [tracePolynomial]
      linarith [ih.2]
  exact strictMono_nat_of_lt_succ fun n ↦ (hstep n).2

theorem poweredNumerator_real_positive {a b : ℤ} (hb : 0 < b) (ha : 4 * b < a)
    {n : ℕ} (hn : 0 < n) : 4 * b ^ n < poweredNumerator a b n := by
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  have haq : 4 * (b : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hx : 2 < (a : ℚ) / b - 2 := by
    have h := (lt_div_iff₀ hbq).mpr haq
    linarith
  have ht := tracePolynomial_strictMono_positive hx hn
  change 2 < tracePolynomial ((a : ℚ) / b - 2) n at ht
  have h : 4 * (b : ℚ) ^ n < (poweredNumerator a b n : ℚ) := by
    rw [poweredNumerator_eq hb.ne' n, mul_comm 4]
    apply mul_lt_mul_of_pos_left _ (pow_pos hbq n)
    linarith
  exact_mod_cast h

theorem traceSupport_poweredNumerator {a b : ℤ} (hb : b ≠ 0) (m n : ℕ) :
    traceSupport ((a : ℚ) / b - 2) (m * n) =
      traceSupport ((poweredNumerator a b n : ℚ) / (b : ℚ) ^ n - 2) m := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h : (poweredNumerator a b n : ℚ) / (b : ℚ) ^ n - 2 =
      tracePolynomial ((a : ℚ) / b - 2) n := by
    rw [poweredNumerator_eq hb n, mul_comm ((b : ℚ) ^ n),
      mul_div_cancel_right₀ _ (pow_ne_zero n hbq), add_sub_cancel_right]
  rw [h]
  unfold traceSupport
  rw [tracePolynomial_mul]

/-- The exact allowed unsigned cubic factors on the real branch. -/
def cubicFactor (t : ℤ) : Prop :=
  ∃ e : ℕ, t = 3 ^ e ∨ t = 2 * 3 ^ e

private theorem le_two_of_mul_cubicFactor {r s : ℤ} (_hr : 0 < r)
    (hthree : ¬ (3 : ℤ) ∣ r) (h : cubicFactor (r * s)) : r ≤ 2 := by
  have hdiv : r.natAbs ∣ (r * s).natAbs := Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _)
  have hprime : (3 : ℕ).Coprime r.natAbs :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h ↦ hthree (Int.natCast_dvd.mpr h))
  obtain ⟨e, he | he⟩ := h
  · have hd : r.natAbs ∣ 3 ^ e := by
      rw [he] at hdiv
      simpa using hdiv
    have hcop : (3 ^ e).Coprime r.natAbs := hprime.pow_left e
    have hR : r.natAbs ≤ 1 := by
      have heq := hcop.symm.eq_one_of_dvd hd
      omega
    omega
  · have hd : r.natAbs ∣ 2 * 3 ^ e := by
      rw [he] at hdiv
      have hcast : (2 * 3 ^ e : ℤ) = ((2 * 3 ^ e : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, Int.natAbs_natCast] at hdiv
      exact hdiv
    have hcop : r.natAbs.Coprime (3 ^ e) := (hprime.pow_left e).symm
    have hR := Nat.le_of_dvd (by decide : 0 < 2) (hcop.dvd_of_dvd_mul_right hd)
    omega

theorem no_cubicFactor_two_pullback {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    (hr : 4 * b < a) (hc : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b)) :
    ¬ cubicFactor ((a - 2 * b) ^ 2 - b ^ 2) := by
  intro h
  have hfactor : (a - 2 * b) ^ 2 - b ^ 2 = (a - b) * (a - 3 * b) := by ring
  rw [hfactor] at h
  have h₁ : 0 < a - b := by omega
  have h₂ : 0 < a - 3 * b := by omega
  have hnot : ¬ ((3 : ℤ) ∣ a - b ∧ (3 : ℤ) ∣ a - 3 * b) := by
    intro hh
    exact hc ⟨by omega, by omega⟩
  have hsmall : a - b ≤ 2 ∨ a - 3 * b ≤ 2 := by
    by_cases h3 : (3 : ℤ) ∣ a - b
    · right
      rw [mul_comm] at h
      exact le_two_of_mul_cubicFactor h₂ (fun h₃ ↦ hnot ⟨h3, h₃⟩) h
    · exact Or.inl (le_two_of_mul_cubicFactor h₁ h3 h)
  have hcase : (a = 5 ∧ b = 1) ∨ (a = 1 ∧ b = -1) := by
    omega
  have h8 : ¬ cubicFactor 8 := by
    intro hh
    have hh' : (8 : ℤ) ≤ 2 := le_two_of_mul_cubicFactor
      (r := 8) (s := 1) (by decide) (by decide) (by simpa using hh)
    omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h8 h
  · exact h8 h

private theorem cubicFactor_nine_or_small {t : ℤ} (ht : cubicFactor t) :
    9 ∣ t ∨ t ≤ 6 := by
  rcases ht with ⟨e, he⟩
  cases e with
  | zero => norm_num at he ⊢; omega
  | succ e =>
    cases e with
    | zero => norm_num at he ⊢; omega
    | succ e =>
      left
      simp only [pow_succ] at he
      rcases he with h | h
      · exact ⟨3 ^ e, by rw [h]; ring⟩
      · exact ⟨2 * 3 ^ e, by rw [h]; ring⟩

private theorem three_dvd_of_three_dvd_cube (z : ℤ) (hz : (3 : ℤ) ∣ z ^ 3) :
    (3 : ℤ) ∣ z := by
  have h : (z : ZMod 3) ^ 3 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0) |>.mp h)

theorem nine_not_dvd_cubic_pullback {a b : ℤ} (hc : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b)) :
    ¬ (9 : ℤ) ∣ a * (a - 3 * b) ^ 2 - b ^ 3 := by
  intro h
  let y := a - b
  have hpoly : a * (a - 3 * b) ^ 2 - b ^ 3 = y ^ 3 - 3 * b * y ^ 2 + 3 * b ^ 3 := by
    dsimp [y]
    ring
  rw [hpoly] at h
  have hy : (3 : ℤ) ∣ y := by
    apply three_dvd_of_three_dvd_cube
    have h₁ : (3 : ℤ) ∣ 9 := by decide
    have h₂ := dvd_trans h₁ h
    have h₃ : (3 : ℤ) ∣ 3 * b * y ^ 2 := ⟨b * y ^ 2, by ring⟩
    have h₄ : (3 : ℤ) ∣ 3 * b ^ 3 := ⟨b ^ 3, rfl⟩
    have h₅ := dvd_sub (dvd_add h₂ h₃) h₄
    convert h₅ using 1
    ring
  rcases hy with ⟨k, hk⟩
  rw [hk] at h
  have h₁ : (3 * k) ^ 3 - 3 * b * (3 * k) ^ 2 + 3 * b ^ 3 =
      9 * (3 * k ^ 3 - 3 * b * k ^ 2) + 3 * b ^ 3 := by ring
  rw [h₁] at h
  have hb : (3 : ℤ) ∣ b := by
    apply three_dvd_of_three_dvd_cube
    omega
  exact hc ⟨by dsimp [y] at hk; omega, hb⟩

theorem no_cubicFactor_three_pullback {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    (hr : 4 * b < a) (hc : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b)) :
    ¬ cubicFactor (a * (a - 3 * b) ^ 2 - b ^ 3) := by
  intro h
  rcases cubicFactor_nine_or_small h with h₉ | h₆
  · exact nine_not_dvd_cubic_pullback hc h₉
  · by_cases hpos : 0 < b
    · have ha' : 4 * b + 1 ≤ a := by omega
      have hb' : 0 ≤ b := hpos.le
      have hdiff : b + 1 ≤ a - 3 * b := by omega
      have hsquare : (b + 1) ^ 2 ≤ (a - 3 * b) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ a - 4 * b - 1 by omega)
          (show 0 ≤ a - 2 * b + 1 by omega)]
      have hmul := mul_le_mul ha' hsquare (sq_nonneg _) (by omega : 0 ≤ a)
      nlinarith [show 1 ≤ b ^ 2 by nlinarith, show 1 ≤ b ^ 3 by nlinarith]
    · have hb' : b ≤ -1 := by omega
      have hdiff : 4 ≤ a - 3 * b := by omega
      have hsquare : 16 ≤ (a - 3 * b) ^ 2 := by nlinarith
      have hmul := mul_le_mul (show 1 ≤ a by omega) hsquare (by decide : (0 : ℤ) ≤ 16) ha.le
      have hcub : b ^ 3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
      nlinarith


end LSE
