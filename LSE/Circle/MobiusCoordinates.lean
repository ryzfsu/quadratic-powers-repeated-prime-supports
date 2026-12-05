/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.SmallMultipliers
public import LSE.Arithmetic.TraceSupport

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE.Circle

private theorem no_common_two {u v : ℤ} (h : IsCoprime u v)
    (hu : 2 ∣ u) (hv : 2 ∣ v) : False := by
  obtain ⟨r, s, hrs⟩ := h
  have hd : (2 : ℤ) ∣ 1 := hrs ▸ dvd_add
    (dvd_mul_of_dvd_right hu r) (dvd_mul_of_dvd_right hv s)
  exact (by decide : ¬ (2 : ℤ) ∣ 1) hd

private theorem mobius_pair_properties {y : ℚ} (hy : 0 < y) (hy2 : y < 2) :
    let (a, b) := mobiusPair y
    0 < a ∧ a < b ∧ IsCoprime a b ∧
      (y * ((a : ℚ) + (b : ℚ)) = 2 * ((b : ℚ) - (a : ℚ))) := by
  dsimp only [mobiusPair]
  let q := mobiusRatio y
  let a := q.num
  let b : ℤ := q.den
  have hbz : 0 < b := by
    change 0 < (q.den : ℤ)
    exact_mod_cast q.den_pos
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hbz
  have hqpos : 0 < q := div_pos (by linarith) (by linarith)
  have hqone : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hden : (a : ℚ) / (b : ℚ) = q := by simpa [a, b] using q.num_div_den
  have ha0 : (0 : ℚ) < (a : ℚ) := (div_pos_iff_of_pos_right hbq).mp (hden ▸ hqpos)
  have hab : (a : ℚ) < (b : ℚ) := (div_lt_one hbq).mp (hden ▸ hqone)
  have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr (by
    change a.natAbs.gcd b.natAbs = 1
    simpa [a, b] using q.reduced.gcd_eq_one)
  refine ⟨by exact_mod_cast ha0, by exact_mod_cast hab, hcop, ?_⟩
  have h := (div_eq_div_iff hbq.ne' (show (2 + y : ℚ) ≠ 0 by linarith)).mp hden
  change y * ((a : ℚ) + (b : ℚ)) = 2 * ((b : ℚ) - (a : ℚ))
  linear_combination h

private theorem mobius_pair_integer_scale {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hsmall : u < 2 * v) :
    let (a, b) := mobiusPair ((u : ℚ) / (v : ℚ))
    ∃ c : ℤ, (c = 1 ∨ c = 2 ∨ c = 4) ∧
      2 * v - u = c * a ∧ 2 * v + u = c * b := by
  let y := (u : ℚ) / (v : ℚ)
  let q := mobiusRatio y
  let a := q.num
  let b : ℤ := q.den
  have hvq : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
  have hy : 0 < y := div_pos (by exact_mod_cast hu) hvq
  have hy2 : y < 2 := (div_lt_iff₀ hvq).mpr (by exact_mod_cast hsmall)
  have hq : ((2 * v - u : ℤ) : ℚ) / ((2 * v + u : ℤ) : ℚ) = q := by
    unfold q mobiusRatio y
    push_cast
    field_simp
  have hq' : Rat.divInt (2 * v - u) (2 * v + u) = q := by
    simpa only [Rat.divInt_eq_div] using hq
  obtain ⟨c, hca, hcb⟩ := Rat.num_den_mk (show 2 * v + u ≠ 0 by omega) hq'.symm
  change 2 * v - u = c * a at hca
  change 2 * v + u = c * b at hcb
  obtain ⟨ha, _, _, _⟩ := mobius_pair_properties hy hy2
  change 0 < a at ha
  have hc : 0 < c := by
    have hpos : 0 < c * a := by omega
    exact pos_of_mul_pos_left hpos ha.le
  have hcu : c ∣ 4 * u := ⟨2 * (b - a), by linear_combination 2 * hcb - 2 * hca⟩
  have hcv : c ∣ 4 * v := ⟨a + b, by linear_combination hcb + hca⟩
  obtain ⟨r, s, hrs⟩ := huv
  have hc4 : c ∣ (4 : ℤ) := by
    convert dvd_add (dvd_mul_of_dvd_right hcu r) (dvd_mul_of_dvd_right hcv s) using 1
    linear_combination -4 * hrs
  obtain ⟨k, hk⟩ := hc4
  have hkpos : 0 < k := by
    have hpos : 0 < c * k := by omega
    exact pos_of_mul_pos_right hpos hc.le
  have hcle : c ≤ 4 := by nlinarith [mul_nonneg hc.le (show 0 ≤ k - 1 by omega)]
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases hcases with h | h | h | h
  · exact ⟨c, Or.inl h, hca, hcb⟩
  · exact ⟨c, Or.inr (Or.inl h), hca, hcb⟩
  · rw [h] at hk
    omega
  · exact ⟨c, Or.inr (Or.inr h), hca, hcb⟩

theorem mobius_double_condition {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hsmall : u < 2 * v) :
    let (a, b) := mobiusPair ((u : ℚ) / (v : ℚ))
    (b - a = 1 ∨ b - a = 2) ↔ (u = 1 ∨ u = 2) := by
  let y := (u : ℚ) / (v : ℚ)
  let a := (mobiusPair y).1
  let b := (mobiusPair y).2
  change (b - a = 1 ∨ b - a = 2) ↔ (u = 1 ∨ u = 2)
  have hvq : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
  have hy : 0 < y := div_pos (by exact_mod_cast hu) hvq
  have hy2 : y < 2 := (div_lt_iff₀ hvq).mpr (by exact_mod_cast hsmall)
  obtain ⟨_, _, hab, _⟩ := mobius_pair_properties hy hy2
  change IsCoprime a b at hab
  obtain ⟨c, hc, hca, hcb⟩ := mobius_pair_integer_scale hu hv huv hsmall
  change 2 * v - u = c * a at hca
  change 2 * v + u = c * b at hcb
  rcases hc with rfl | rfl | rfl
  · simp only [one_mul] at hca hcb
    have hou : ¬ 2 ∣ u := fun h ↦ no_common_two hab (by omega) (by omega)
    omega
  · omega
  · have heu : 2 ∣ u := by omega
    have hov : ¬ 2 ∣ v := fun h ↦ no_common_two huv heu h
    omega

private theorem sum_power_iff {u v : ℤ} (huv : IsCoprime u v) (e : ℕ) :
    u + v = 3 ^ e * |u - v| ↔ |u - v| = 1 ∧ u + v = 3 ^ e := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (show Odd (3 : ℤ) from by decide).pow (n := e)
    rw [hk] at h
    have hdvd : |u - v| ∣ u ∧ |u - v| ∣ v := by
      rcases le_total v u with hle | hle
      · have ha : |u - v| = u - v := abs_of_nonneg (by omega)
        rw [ha] at h ⊢
        exact ⟨⟨k + 1, by nlinarith only [h]⟩, ⟨k, by nlinarith only [h]⟩⟩
      · have ha : |u - v| = -(u - v) := abs_of_nonpos (by omega)
        rw [ha] at h ⊢
        exact ⟨⟨k, by nlinarith only [h]⟩, ⟨k + 1, by nlinarith only [h]⟩⟩
    obtain ⟨r, s, hrs⟩ := huv
    have hd : |u - v| ∣ (1 : ℤ) := hrs ▸ dvd_add
      (dvd_mul_of_dvd_right hdvd.1 r) (dvd_mul_of_dvd_right hdvd.2 s)
    have hgap := Int.eq_one_of_dvd_one (abs_nonneg (u - v)) hd
    exact ⟨hgap, by simpa [hgap, hk] using h⟩
  · rintro ⟨hgap, hsum⟩
    simpa [hgap] using hsum

theorem mobius_triple_condition {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hsmall : u < 2 * v) :
    let (a, b) := mobiusPair ((u : ℚ) / (v : ℚ))
    (3 * a ≠ b ∧ ∃ e : ℕ, 0 < e ∧
        ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ e) ↔
      |u - v| = 1 ∧ ∃ e : ℕ, 0 < e ∧ u + v = 3 ^ e := by
  let y := (u : ℚ) / (v : ℚ)
  let a := (mobiusPair y).1
  let b := (mobiusPair y).2
  change (3 * a ≠ b ∧ ∃ e : ℕ, 0 < e ∧
      ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ e) ↔ _
  obtain ⟨c, _, ha, hb⟩ := mobius_pair_integer_scale hu hv huv hsmall
  change 2 * v - u = c * a at ha
  change 2 * v + u = c * b at hb
  have hc : c ≠ 0 := by
    intro hc
    simp [hc] at hb
    omega
  have hplus : c * (3 * b - a) = 4 * (u + v) := by linear_combination ha - 3 * hb
  have hminus : c * (3 * a - b) = 4 * (v - u) := by linear_combination hb - 3 * ha
  have hcpos : 0 ≤ c := by
    have hbpos : 0 < b := by
      change 0 < ((mobiusRatio y).den : ℤ)
      exact_mod_cast (mobiusRatio y).den_pos
    exact (pos_of_mul_pos_left (show 0 < c * b by omega) hbpos.le).le
  have habs : c * |3 * a - b| = 4 * |u - v| := by
    have h := congrArg abs hminus
    simpa only [abs_mul, abs_of_nonneg hcpos, abs_of_nonneg (by decide : (0 : ℤ) ≤ 4),
      abs_sub_comm v u] using h
  have hne : 3 * a ≠ b ↔ u ≠ v := by
    have hscale : c * (3 * a - b) = 0 ↔ 4 * (v - u) = 0 := by rw [hminus]
    simpa [hc, sub_eq_zero, ne_comm] using not_congr hscale
  have hratio (hn : 3 * a ≠ b) (e : ℕ) :
      ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ e ↔
        u + v = 3 ^ e * |u - v| := by
    have hden : (((|3 * a - b| : ℤ) : ℚ)) ≠ 0 := by
      exact_mod_cast (abs_ne_zero.mpr (sub_ne_zero.mpr hn))
    rw [div_eq_iff hden]
    have hcast : (((3 * b - a : ℤ) : ℚ) = (3 : ℚ) ^ e * ((|3 * a - b| : ℤ) : ℚ)) ↔
        3 * b - a = (3 : ℤ) ^ e * |3 * a - b| := by exact_mod_cast Iff.rfl
    rw [hcast]
    have hmul : c * ((3 : ℤ) ^ e * |3 * a - b|) = 4 * (3 ^ e * |u - v|) := by
      rw [mul_left_comm, habs]
      ring
    constructor
    · intro h
      rw [h] at hplus
      rw [hmul] at hplus
      omega
    · intro h
      apply mul_left_cancel₀ hc
      rw [hplus, hmul, h]
  constructor
  · rintro ⟨hn, e, he, hr⟩
    obtain ⟨hgap, hsum⟩ := (sum_power_iff huv e).mp ((hratio hn e).mp hr)
    exact ⟨hgap, e, he, hsum⟩
  · rintro ⟨hgap, e, he, hsum⟩
    have huvn : u ≠ v := by rintro rfl; simp at hgap
    have hn := hne.mpr huvn
    exact ⟨hn, e, he, (hratio hn e).mpr ((sum_power_iff huv e).mpr ⟨hgap, hsum⟩)⟩

private theorem circle_support_eq_trace_one (y : ℚ) :
    support y = traceSupport (y ^ 2 - 2) 1 := by
  have h : 1 - y ^ 2 / 4 = (2 - tracePolynomial (y ^ 2 - 2) 1) / 4 := by
    simp only [tracePolynomial]
    ring
  ext p
  change (p.Prime ∧ (p : ℤ) ∣ (1 - y ^ 2 / 4).num) ↔
    (p.Prime ∧ p ∣ ((2 - tracePolynomial (y ^ 2 - 2) 1) / 4).num.natAbs)
  rw [h, ← Int.natCast_dvd]

private theorem circle_support_eq_trace_two (y : ℚ) :
    support (twice y) = traceSupport (y ^ 2 - 2) 2 := by
  have h : (twice y) ^ 2 - 2 = tracePolynomial (y ^ 2 - 2) 2 := by
    simp only [twice, tracePolynomial]
    ring
  rw [circle_support_eq_trace_one, h]
  rfl

private theorem circle_support_eq_trace_three (y : ℚ) :
    support (thrice y) = traceSupport (y ^ 2 - 2) 3 := by
  have h : (thrice y) ^ 2 - 2 = tracePolynomial (y ^ 2 - 2) 3 := by
    simp only [thrice, tracePolynomial]
    ring
  rw [circle_support_eq_trace_one, h]
  rfl

theorem traceSupport_double_mobius_iff {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hsmall : u < 2 * v) :
    let y := (u : ℚ) / (v : ℚ)
    let (a, b) := mobiusPair y
    traceSupport (y ^ 2 - 2) 2 = traceSupport (y ^ 2 - 2) 1 ↔
      b - a = 1 ∨ b - a = 2 := by
  dsimp only
  rw [← circle_support_eq_trace_two, ← circle_support_eq_trace_one, stays_twice hu hv huv]
  exact (mobius_double_condition hu hv huv hsmall).symm

theorem traceSupport_triple_mobius_iff {u v : ℤ} (hu : 0 < u) (hv : 1 < v)
    (huv : IsCoprime u v) (hsmall : u < 2 * v) :
    let y := (u : ℚ) / (v : ℚ)
    let (a, b) := mobiusPair y
    traceSupport (y ^ 2 - 2) 3 = traceSupport (y ^ 2 - 2) 1 ↔
      3 * a ≠ b ∧ ∃ e : ℕ, 0 < e ∧
        ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ e := by
  dsimp only
  rw [← circle_support_eq_trace_three, ← circle_support_eq_trace_one, stays_thrice hu hv huv]
  exact (mobius_triple_condition hu (by omega) huv hsmall).symm

end LSE.Circle
