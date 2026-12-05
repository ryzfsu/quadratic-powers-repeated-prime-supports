/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.SmallMultipliers
public import LSE.Circle.PrimeMultipliers
public import LSE.Arithmetic.GreatestCommonDivisor
public import LSE.Arithmetic.Powering
public import LSE.Arithmetic.Descent

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE.Circle

theorem traceSupport_one (y : ℚ) : traceSupport (y ^ 2 - 2) 1 = support y := by
  unfold traceSupport support
  rw [tracePolynomial, show (2 - (y ^ 2 - 2)) / 4 = 1 - y ^ 2 / 4 by ring]
  ext p
  change (p.Prime ∧ p ∣ (1 - y ^ 2 / 4).num.natAbs) ↔
    (p.Prime ∧ (p : ℤ) ∣ (1 - y ^ 2 / 4).num)
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]

theorem tracePolynomial_two (y : ℚ) : tracePolynomial y 2 = twice y := by
  simp only [tracePolynomial, twice]
  ring

theorem tracePolynomial_three (y : ℚ) : tracePolynomial y 3 = thrice y := by
  simp only [tracePolynomial, thrice]
  ring

theorem tracePolynomial_square (y : ℚ) (g : ℕ) :
    tracePolynomial (y ^ 2 - 2) g = (tracePolynomial y g) ^ 2 - 2 := by
  have h (z : ℚ) : tracePolynomial z 2 = z ^ 2 - 2 := tracePolynomial_two z
  rw [← h y, tracePolynomial_comp, Nat.mul_comm, ← tracePolynomial_comp, h]

theorem traceSupport_at (y : ℚ) (j : ℕ) :
    traceSupport (y ^ 2 - 2) j = support (tracePolynomial y j) := by
  have h : traceSupport (y ^ 2 - 2) j = traceSupport ((tracePolynomial y j) ^ 2 - 2) 1 := by
    rw [← tracePolynomial_square, traceSupport_mul, Nat.mul_one]
  exact h.trans (traceSupport_one _)

private theorem tracePolynomial_circle_invariant (y : ℚ) (g : ℕ) :
    (tracePolynomial y g) ^ 2 + (tracePolynomial y (g + 1)) ^ 2 -
      y * tracePolynomial y g * tracePolynomial y (g + 1) = 4 - y ^ 2 := by
  induction g with
  | zero => simp only [tracePolynomial]; ring
  | succ g h =>
    change (tracePolynomial y (g + 1)) ^ 2 + (tracePolynomial y (g + 2)) ^ 2 -
      y * tracePolynomial y (g + 1) * tracePolynomial y (g + 2) = 4 - y ^ 2
    rw [tracePolynomial]
    linear_combination h

private theorem tracePolynomial_circle_le {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (g : ℕ) :
    |tracePolynomial y g| ≤ 2 := by
  let a := tracePolynomial y g
  let b := tracePolynomial y (g + 1)
  have h : (2 * b - y * a) ^ 2 = (4 - y ^ 2) * (4 - a ^ 2) := by
    linear_combination 4 * tracePolynomial_circle_invariant y g
  have hy₄ : 0 < 4 - y ^ 2 := by nlinarith
  have hnonneg : 0 ≤ 4 - a ^ 2 := by
    exact nonneg_of_mul_nonneg_right (h ▸ sq_nonneg _) hy₄
  apply abs_le.mpr
  constructor <;> nlinarith

private theorem abs_den (y : ℚ) : |y|.den = y.den := by
  by_cases h : 0 ≤ y
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), Rat.den_neg_eq_den]

private theorem unit_den {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1) : 1 < y.den := by
  have hp := y.den_pos
  by_contra! h
  have hd : y.den = 1 := by omega
  have he : y = (y.num : ℚ) := by rw [← Rat.num_div_den y, hd]; norm_num
  have hl : (0 : ℤ) < y.num := by exact_mod_cast (he ▸ hy : (0 : ℚ) < (y.num : ℚ))
  have hh : y.num < 2 := by exact_mod_cast (he ▸ hy₂ : (y.num : ℚ) < (2 : ℚ))
  have hi : y.num = 1 := by omega
  exact hy₁ (by rw [he, hi]; norm_num)

theorem powered_range {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {g : ℕ} (hg : 0 < g) :
    0 < |tracePolynomial y g| ∧ |tracePolynomial y g| < 2 ∧ |tracePolynomial y g| ≠ 1 := by
  have hden : 1 < |tracePolynomial y g|.den := by
    rw [abs_den, tracePolynomial_den]
    exact one_lt_pow₀ (unit_den hy hy₂ hy₁) hg.ne'
  have h0 : |tracePolynomial y g| ≠ 0 := by
    intro h
    rw [h] at hden
    exact (by decide : ¬ 1 < (0 : ℚ).den) hden
  have h1 : |tracePolynomial y g| ≠ 1 := by
    intro h
    rw [h] at hden
    exact (by decide : ¬ 1 < (1 : ℚ).den) hden
  have h2 : |tracePolynomial y g| ≠ 2 := by
    intro h
    rw [h] at hden
    exact (by decide : ¬ 1 < (2 : ℚ).den) hden
  exact ⟨lt_of_le_of_ne (abs_nonneg _) h0.symm,
    lt_of_le_of_ne (tracePolynomial_circle_le hy hy₂ g) h2, h1⟩

theorem rat_parts {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1) :
    0 < y.num ∧ 1 < (y.den : ℤ) ∧ y.num < 2 * (y.den : ℤ) ∧
      IsCoprime y.num (y.den : ℤ) := by
  let v : ℤ := y.den
  change 0 < y.num ∧ 1 < v ∧ y.num < 2 * v ∧ IsCoprime y.num v
  have hq : y = (y.num : ℚ) / (v : ℚ) := by
    simp only [v, Int.cast_natCast, Rat.num_div_den]
  have hv : 1 < v := by
    dsimp only [v]
    exact_mod_cast unit_den hy hy₂ hy₁
  have h0 : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (show 0 < v by omega)
  have hp : (0 : ℚ) < (y.num : ℚ) := (div_pos_iff_of_pos_right h0).mp (hq ▸ hy)
  have h2 : (y.num : ℚ) < 2 * (v : ℚ) := (div_lt_iff₀ h0).mp (hq ▸ hy₂)
  refine ⟨by exact_mod_cast hp, hv, by exact_mod_cast h2, ?_⟩
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  simpa only [Int.gcd, v, Int.natAbs_natCast] using y.reduced

private theorem prime_two_step {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1) :
    traceSupport (y ^ 2 - 2) 2 = traceSupport (y ^ 2 - 2) 1 ↔
    y.num = 1 ∨ y.num = 2 := by
  obtain ⟨hu, hv, _, hcop⟩ := rat_parts hy hy₂ hy₁
  rw [traceSupport_at, traceSupport_one, tracePolynomial_two]
  conv_lhs => rw [← Rat.num_div_den y]
  exact stays_twice hu (by omega) hcop

private theorem prime_three_step {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1) :
    traceSupport (y ^ 2 - 2) 3 = traceSupport (y ^ 2 - 2) 1 ↔
    |y.num - (y.den : ℤ)| = 1 ∧ ∃ e : ℕ, 0 < e ∧ y.num + (y.den : ℤ) = 3 ^ e := by
  obtain ⟨hu, hv, _, hcop⟩ := rat_parts hy hy₂ hy₁
  rw [traceSupport_at, traceSupport_one, tracePolynomial_three]
  conv_lhs => rw [← Rat.num_div_den y]
  exact stays_thrice hu hv hcop

private theorem prime_ge5_step {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    traceSupport (y ^ 2 - 2) p = traceSupport (y ^ 2 - 2) 1 ↔ y = 1 / 2 ∧ p = 5 := by
  obtain ⟨hu, hv, hlt, _⟩ := rat_parts hy hy₂ hy₁
  have hp₂ : p ≠ 2 := by omega
  have hodd := hp.odd_of_ne_two hp₂
  obtain ⟨m, hm⟩ := hodd
  have hmp : p = 2 * m + 1 := by omega
  subst p
  have hcopN : y.num.natAbs.Coprime y.den := y.reduced
  have hltN : y.num.natAbs < 2 * y.den := by omega
  have hvN : 2 ≤ y.den := by omega
  have huN : 0 < y.num.natAbs := by omega
  have hn : ((y.num.natAbs : ℕ) : ℚ) = y.num := by
    simpa only [Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ℚ)) (Int.natAbs_of_nonneg hu.le)
  have hcriterion := circle_traceSupport_largePrime_iff huN hltN hvN hcopN hp hp5
  rw [hn, Rat.num_div_den] at hcriterion
  rw [hcriterion]
  constructor
  · rintro ⟨hu, hv, hp⟩
    have huZ : y.num = 1 := by omega
    exact ⟨by rw [← Rat.num_div_den y, huZ, hv]; norm_num, hp⟩
  · rintro ⟨he, hp⟩
    rw [he]
    exact ⟨by norm_num, by norm_num, hp⟩

theorem power_source (y : ℚ) (g : ℕ) :
    tracePolynomial (y ^ 2 - 2) g = |tracePolynomial y g| ^ 2 - 2 := by
  rw [tracePolynomial_square, sq_abs]

private theorem square_source_no_small {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    (h : traceSupport (y ^ 2 - 2) 2 = traceSupport (y ^ 2 - 2) 1) :
    traceSupport (y ^ 2 - 2) 4 ≠ traceSupport (y ^ 2 - 2) 2 ∧
    traceSupport (y ^ 2 - 2) 6 ≠ traceSupport (y ^ 2 - 2) 2 := by
  obtain ⟨hu, hv, _, hcop⟩ := rat_parts hy hy₂ hy₁
  have hs2 : support (twice y) = support y := by
    rw [← tracePolynomial_two, ← traceSupport_at, ← traceSupport_one]
    exact h
  have hq : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by simp [Rat.num_div_den]
  have hraw := repeat_twice_then_small hu hv hcop (hq.symm ▸ hs2)
  rw [hq] at hraw
  rw [← tracePolynomial_two, ← tracePolynomial_two, tracePolynomial_comp, ← tracePolynomial_three, tracePolynomial_comp,
    ← traceSupport_at, ← traceSupport_at, ← traceSupport_at] at hraw
  exact hraw

private theorem cubic_source_no_cubic {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    (h : traceSupport (y ^ 2 - 2) 3 = traceSupport (y ^ 2 - 2) 1) :
    traceSupport (y ^ 2 - 2) 9 ≠ traceSupport (y ^ 2 - 2) 3 := by
  obtain ⟨hu, hv, _, hcop⟩ := rat_parts hy hy₂ hy₁
  have hs3 : support (thrice y) = support y := by
    rw [← tracePolynomial_three, ← traceSupport_at, ← traceSupport_one]
    exact h
  have hq : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by simp [Rat.num_div_den]
  have hraw := repeat_thrice_then_thrice hu hv hcop (hq.symm ▸ hs3)
  rw [hq] at hraw
  rw [← tracePolynomial_three, ← tracePolynomial_three, tracePolynomial_comp, ← traceSupport_at,
    ← traceSupport_at] at hraw
  exact hraw

private theorem exceptional_source_forces_index_one {y : ℚ} {g : ℕ}
    (hg : 0 < g) (he : |tracePolynomial y g| = 1 / 2) : g = 1 :=
  (tracePolynomial_exceptional_pullback hg he).1

private theorem prime_cases {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h₂ := hp.two_le
  by_contra! h
  have h4 : p = 4 := by omega
  subst p
  exact (by decide : ¬ Nat.Prime 4) hp

private theorem equal_relative_allowed {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {k : ℕ} (hk : 0 < k)
    (he : traceSupport (y ^ 2 - 2) k = traceSupport (y ^ 2 - 2) 1) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ (k = 5 ∧ y = 1 / 2) := by
  let S := traceSupport (y ^ 2 - 2)
  have hmono : ∀ i j, 0 < i → i ∣ j → S i ⊆ S j := fun _ _ _ h ↦ traceSupport_mono _ h
  have hstop (t p : ℕ) (ht : 1 < t) (hp : p.Prime) (hs : S 1 = S t) :
      S t ≠ S ((1 * t) * p) := by
    rw [Nat.one_mul]
    intro hlast
    have ht₀ : 0 < t := by omega
    obtain ⟨hz, hz₂, hz₁⟩ := powered_range hy hy₂ hy₁ ht₀
    have hrew : traceSupport (|tracePolynomial y t| ^ 2 - 2) p =
        traceSupport (|tracePolynomial y t| ^ 2 - 2) 1 := by
      rw [← power_source, traceSupport_mul, traceSupport_mul, Nat.mul_one]
      exact hlast.symm
    have hp' : p = 2 ∨ p = 3 := by
      rcases prime_cases hp with h2 | h3 | h5
      · exact Or.inl h2
      · exact Or.inr h3
      · have hexc := ((prime_ge5_step hz hz₂ hz₁ hp h5).mp hrew).1
        have ht1 := exceptional_source_forces_index_one ht₀ hexc
        omega
    have hfull : S 1 = S (t * p) := hs.trans hlast
    obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    have hqS : S q = S 1 := (support_interval hmono (by decide) hq.pos (one_dvd q) hqt hs).1.symm
    rcases prime_cases hq with hq2 | hq3 | hq5
    · subst q
      obtain ⟨h4, h6⟩ := square_source_no_small hy hy₂ hy₁ hqS
      rcases hp' with h2 | h3
      · subst p
        have hdiv : 4 ∣ t * 2 := by simpa using Nat.mul_dvd_mul_right hqt 2
        have hh := (support_interval hmono (by decide) (by decide) (one_dvd 4) hdiv hfull).1
        exact h4 (hh.symm.trans hqS.symm)
      · subst p
        have hdiv : 6 ∣ t * 3 := by simpa using Nat.mul_dvd_mul_right hqt 3
        have hh := (support_interval hmono (by decide) (by decide) (one_dvd 6) hdiv hfull).1
        exact h6 (hh.symm.trans hqS.symm)
    · subst q
      rcases hp' with h2 | h3
      · subst p
        have hdiv : 6 ∣ t * 2 := by simpa using Nat.mul_dvd_mul_right hqt 2
        have hh := (support_interval hmono (by decide) (by decide) (one_dvd 6) hdiv hfull).1
        have h2S := (support_interval hmono (by decide) (by decide) (one_dvd 2)
          (show 2 ∣ 6 by decide) hh).1.symm
        exact (square_source_no_small hy hy₂ hy₁ h2S).2 (hh.symm.trans h2S.symm)
      · subst p
        have hdiv : 9 ∣ t * 3 := by simpa using Nat.mul_dvd_mul_right hqt 3
        have hh := (support_interval hmono (by decide) (by decide) (one_dvd 9) hdiv hfull).1
        exact (cubic_source_no_cubic hy hy₂ hy₁ hqS) (hh.symm.trans hqS.symm)
    · obtain ⟨r, hr⟩ := hqt
      have hz2 : S 1 = S (p * r * q) := by
        convert hfull using 1
        rw [hr]
        ac_rfl
      have hmono' : p * r ∣ p * r * q := dvd_mul_right _ _
      have hp_r : 0 < p * r := by
        apply Nat.mul_pos hp.pos
        by_contra! hr0
        have hzero : r = 0 := by omega
        simp [hzero] at hr
        omega
      have hmid := support_interval hmono (by decide) hp_r (one_dvd _) hmono' hz2
      have hgt : 1 < p * r := by
        have hpos : 1 ≤ r := by
          by_contra! hr0
          have hzero : r = 0 := by omega
          simp [hzero] at hr
          omega
        calc
          1 < p := hp.one_lt
          _ ≤ p * r := by simpa using Nat.mul_le_mul_left p hpos
      obtain ⟨hh, hh₂, hh₁⟩ := powered_range hy hy₂ hy₁ hp_r
      have hlast' : traceSupport ((|tracePolynomial y (p * r)|) ^ 2 - 2) q =
          traceSupport ((|tracePolynomial y (p * r)|) ^ 2 - 2) 1 := by
        rw [← power_source, traceSupport_mul, traceSupport_mul, Nat.mul_one]
        exact hmid.2.symm
      have hexc := ((prime_ge5_step hh hh₂ hh₁ hq hq5).mp hlast').1
      have hindex := exceptional_source_forces_index_one hp_r hexc
      omega
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  have hk' : 1 < k := by omega
  have hkP : k.Prime := support_relative_index_prime hmono (g := 1) (by decide) hk'
    (by simpa [S] using he.symm) (by simpa only [Nat.one_mul] using hstop)
  rcases prime_cases hkP with h2 | h3 | h5
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · obtain ⟨hyex, hk5⟩ := (prime_ge5_step hy hy₂ hy₁ hkP h5).mp he
    exact Or.inr (Or.inr (Or.inr ⟨hk5, hyex⟩))

/-- Every relative index in a circular support fiber is described by the local step tests. -/
theorem circle_relative_carrier {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {g k : ℕ} (hg : 0 < g) (hk : 0 < k) :
    traceSupport (y ^ 2 - 2) (g * k) = traceSupport (y ^ 2 - 2) g ↔
      let z := |tracePolynomial y g|
      k = 1 ∨ (k = 2 ∧ (z.num = 1 ∨ z.num = 2)) ∨
        (k = 3 ∧ |z.num - (z.den : ℤ)| = 1 ∧
          ∃ e : ℕ, 0 < e ∧ z.num + (z.den : ℤ) = 3 ^ e) ∨
        (k = 5 ∧ g = 1 ∧ y = 1 / 2) := by
  dsimp only
  let z := |tracePolynomial y g|
  obtain ⟨hz, hz₂, hz₁⟩ := powered_range hy hy₂ hy₁ hg
  have he (j : ℕ) : traceSupport (z ^ 2 - 2) j = traceSupport (y ^ 2 - 2) (g * j) := by
    rw [← power_source, traceSupport_mul]
  have he1 : traceSupport (z ^ 2 - 2) 1 = traceSupport (y ^ 2 - 2) g := by
    rw [he, Nat.mul_one]
  rw [← he k, ← he1]
  constructor
  · intro h
    rcases equal_relative_allowed hz hz₂ hz₁ hk h with h1 | h2 | h3 | h5
    · exact Or.inl h1
    · subst k
      exact Or.inr (Or.inl ⟨rfl, (prime_two_step hz hz₂ hz₁).mp h⟩)
    · subst k
      exact Or.inr (Or.inr (Or.inl ⟨rfl, (prime_three_step hz hz₂ hz₁).mp h⟩))
    · obtain ⟨hk5, hex⟩ := h5
      have hg1 : g = 1 := exceptional_source_forces_index_one hg hex
      have hyex : y = 1 / 2 := by simpa [z, hg1, tracePolynomial, abs_of_pos hy] using hex
      exact Or.inr (Or.inr (Or.inr ⟨hk5, hg1, hyex⟩))
  · rintro (rfl | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, hg1, hyex⟩)
    · rfl
    · exact (prime_two_step hz hz₂ hz₁).mpr h2
    · exact (prime_three_step hz hz₂ hz₁).mpr h3
    · have h : z = 1 / 2 := by simpa [z, hg1, tracePolynomial, abs_of_pos hy] using hyex
      exact (prime_ge5_step hz hz₂ hz₁ (by decide) (by decide)).mpr ⟨h, rfl⟩

private theorem both_small_steps_exceptional {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    (h2 : traceSupport (y ^ 2 - 2) 2 = traceSupport (y ^ 2 - 2) 1)
    (h3 : traceSupport (y ^ 2 - 2) 3 = traceSupport (y ^ 2 - 2) 1) :
    y = 1 / 2 := by
  obtain ⟨hu, hv, _, hcop⟩ := rat_parts hy hy₂ hy₁
  have hq : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by simp [Rat.num_div_den]
  have h₂ : support (twice y) = support y := by
    rw [← tracePolynomial_two, ← traceSupport_at, ← traceSupport_one]
    exact h2
  have h₃ : support (thrice y) = support y := by
    rw [← tracePolynomial_three, ← traceSupport_at, ← traceSupport_one]
    exact h3
  obtain ⟨hu1, hv2⟩ := twice_and_thrice hu hv hcop (hq.symm ▸ h₂) (hq.symm ▸ h₃)
  rw [← hq, hu1, hv2]
  norm_num

/-- The exceptional circular support occurs at exactly the four listed indices. -/
theorem exceptional_fiber {j : ℕ} (hj : 0 < j) :
    traceSupport ((1 / 2 : ℚ) ^ 2 - 2) j = traceSupport ((1 / 2 : ℚ) ^ 2 - 2) 1 ↔
    j ∈ ({1, 2, 3, 5} : Finset ℕ) := by
  constructor
  · intro h
    have ha := equal_relative_allowed (y := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) hj h
    simpa [Finset.mem_insert, Finset.mem_singleton] using ha
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · rfl
    · rw [traceSupport_at, tracePolynomial_two, traceSupport_one]
      exact exceptional_steps.1
    · rw [traceSupport_at, tracePolynomial_three, traceSupport_one]
      exact exceptional_steps.2.1
    · exact (prime_ge5_step (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide)).mpr ⟨rfl, rfl⟩

/-- A circular orbit with three distinct occurrences has the exceptional seed and support. -/
theorem circle_three_collision {y : ℚ} (hy : 0 < y) (hy₂ : y < 2) (hy₁ : y ≠ 1)
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hijS : traceSupport (y ^ 2 - 2) i = traceSupport (y ^ 2 - 2) j)
    (hikS : traceSupport (y ^ 2 - 2) i = traceSupport (y ^ 2 - 2) k) :
    y = 1 / 2 ∧ traceSupport (y ^ 2 - 2) i = traceSupport (y ^ 2 - 2) 1 := by
  let S := traceSupport (y ^ 2 - 2)
  have hex : ∃ n, 0 < n ∧ S n = S i := ⟨i, hi, rfl⟩
  let g := Nat.find hex
  have hg : 0 < g ∧ S g = S i := Nat.find_spec hex
  have hgmin (n : ℕ) (hn : 0 < n) (hs : S n = S g) : g ≤ n :=
    Nat.find_min' hex ⟨hn, hs.trans hg.2⟩
  have hgi : g ≤ i := hgmin i hi hg.2.symm
  have hj : S j = S g := hijS.symm.trans hg.2.symm
  have hk : S k = S g := hikS.symm.trans hg.2.symm
  obtain ⟨t, ht⟩ := traceSupport_min_dvd (y ^ 2 - 2) g j hg.1 hj hgmin
  obtain ⟨u, hu⟩ := traceSupport_min_dvd (y ^ 2 - 2) g k hg.1 hk hgmin
  have hgtj : g < g * t := by omega
  have hgtk : g < g * u := by omega
  have ht2 : 1 < t := by
    by_contra! h
    have hh := Nat.mul_le_mul_left g h
    omega
  have hu2 : 1 < u := by
    by_contra! h
    have hh := Nat.mul_le_mul_left g h
    omega
  have htu : t ≠ u := by
    intro h
    rw [h] at ht
    omega
  rw [ht] at hj
  rw [hu] at hk
  let z := |tracePolynomial y g|
  obtain ⟨hz, hz₂, hz₁⟩ := powered_range hy hy₂ hy₁ hg.1
  have hrew (n : ℕ) : traceSupport (z ^ 2 - 2) n = S (g * n) := by
    rw [← power_source, traceSupport_mul]
  have hrew1 : traceSupport (z ^ 2 - 2) 1 = S g := by rw [hrew, Nat.mul_one]
  have htS : traceSupport (z ^ 2 - 2) t = traceSupport (z ^ 2 - 2) 1 := by
    rw [hrew, hrew1]
    exact hj
  have huS : traceSupport (z ^ 2 - 2) u = traceSupport (z ^ 2 - 2) 1 := by
    rw [hrew, hrew1]
    exact hk
  have hze : z = 1 / 2 := by
    rcases equal_relative_allowed hz hz₂ hz₁ (by omega) htS with h | h | h | h
    · omega
    · rcases equal_relative_allowed hz hz₂ hz₁ (by omega) huS with h' | h' | h' | h'
      · omega
      · omega
      · subst t u
        exact both_small_steps_exceptional hz hz₂ hz₁ htS huS
      · exact h'.2
    · rcases equal_relative_allowed hz hz₂ hz₁ (by omega) huS with h' | h' | h' | h'
      · omega
      · subst t u
        exact both_small_steps_exceptional hz hz₂ hz₁ huS htS
      · omega
      · exact h'.2
    · exact h.2
  have hg1 : g = 1 := exceptional_source_forces_index_one hg.1 hze
  have hye : y = 1 / 2 := by simpa [z, hg1, tracePolynomial, abs_of_pos hy] using hze
  exact ⟨hye, hg.2.symm.trans (by rw [hg1])⟩

end LSE.Circle
