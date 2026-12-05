/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Statement

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace LSE.Circle

def intSupport (a : ℤ) : Set ℕ := {p | p.Prime ∧ (p : ℤ) ∣ a}

def ratSupport (a : ℚ) : Set ℕ := intSupport a.num

private theorem dvd_cast_iff {p : ℕ} {a : ℤ} :
    (p : ℤ) ∣ a ↔ p ∣ a.natAbs := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]

private theorem prime_cast {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp hp

private theorem support_fraction {n d : ℤ} (hd : 0 < d) (h : IsCoprime n d) :
    ratSupport ((n : ℚ) / (d : ℚ)) = intSupport n := by
  rw [ratSupport, Rat.num_div_eq_of_coprime hd (Int.isCoprime_iff_gcd_eq_one.mp h)]

private theorem support_mul_sq (a b : ℤ) :
    intSupport (a * b ^ 2) = intSupport a ∪ intSupport b := by
  ext p
  change (p.Prime ∧ (p : ℤ) ∣ a * b ^ 2) ↔
    (p.Prime ∧ (p : ℤ) ∣ a) ∨ (p.Prime ∧ (p : ℤ) ∣ b)
  constructor
  · rintro ⟨hp, hab⟩
    rcases (prime_cast hp).dvd_mul.mp hab with ha | hb
    · exact Or.inl ⟨hp, ha⟩
    · exact Or.inr ⟨hp, (prime_cast hp).dvd_of_dvd_pow hb⟩
  · rintro (⟨hp, ha⟩ | ⟨hp, hb⟩)
    · exact ⟨hp, dvd_mul_of_dvd_left ha _⟩
    · exact ⟨hp, dvd_mul_of_dvd_right (dvd_pow hb (by decide : 2 ≠ 0)) _⟩

private theorem no_common_prime {a b : ℤ} (hab : IsCoprime a b) {p : ℕ}
    (hp : p.Prime) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
  obtain ⟨c, d, h⟩ := hab
  have hh : (p : ℤ) ∣ 1 :=
    h ▸ dvd_add (dvd_mul_of_dvd_right ha c) (dvd_mul_of_dvd_right hb d)
  have : p ∣ 1 := by exact_mod_cast hh
  exact hp.ne_one (Nat.dvd_one.mp this)

private theorem isCoprime_right_neg {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime a (-b) := by
  obtain ⟨c, d, h⟩ := hab
  exact ⟨c, -d, by simpa using h⟩

private theorem isCoprime_odd_two {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) :
    IsCoprime u 2 := by
  have h : u % 2 = 1 := by omega
  exact ⟨1, -(u / 2), by omega⟩

private theorem isCoprime_sub_right {a b c : ℤ}
    (hab : IsCoprime a b) (hc : b ∣ c) : IsCoprime (a - c) b := by
  obtain ⟨r, s, hrs⟩ := hab
  obtain ⟨k, hk⟩ := hc
  refine ⟨r, s + r * k, ?_⟩
  rw [hk]
  linear_combination hrs

/-- Prime divisors of the circular discriminant at a twice-normalized trace. -/
def support (y : ℚ) : Set ℕ := ratSupport (1 - y ^ 2 / 4)

/-- Twice the second Chebyshev evaluation at half the input. -/
def twice (y : ℚ) : ℚ := y ^ 2 - 2

/-- Twice the third Chebyshev evaluation at half the input. -/
def thrice (y : ℚ) : ℚ := y ^ 3 - 3 * y

theorem support_neg (y : ℚ) : support (-y) = support y := by
  simp [support]

private theorem twice_discriminant (y : ℚ) :
    1 - twice y ^ 2 / 4 = (1 - y ^ 2 / 4) * y ^ 2 := by
  unfold twice
  ring

private theorem thrice_discriminant (y : ℚ) :
    1 - thrice y ^ 2 / 4 = (1 - y ^ 2 / 4) * (y ^ 2 - 1) ^ 2 := by
  unfold thrice
  ring

private theorem support_fraction_step {n d b v : ℤ} (hd : 0 < d) (hv : 0 < v)
    (hnd : IsCoprime n d) (hnv : IsCoprime n v) (hbd : IsCoprime b d)
    (hbv : IsCoprime b v) :
    ratSupport (((n : ℚ) / (d : ℚ)) * ((b : ℚ) / (v : ℚ)) ^ 2) =
      intSupport n ∪ intSupport b := by
  rw [div_pow, ← mul_div_mul_comm]
  simp only [← Int.cast_pow, ← Int.cast_mul]
  have h : IsCoprime (n * b ^ 2) (d * v ^ 2) :=
    (hnd.mul_right (hnv.pow_right)).mul_left
      ((hbd.mul_right (hbv.pow_right)).pow_left)
  rw [support_fraction (by positivity : 0 < d * v ^ 2) h, support_mul_sq]

private theorem odd_base {u v : ℤ} (hv : 0 < v) (hu2 : ¬ (2 : ℤ) ∣ u)
    (huv : IsCoprime u v) :
    1 - ((u : ℚ) / (v : ℚ)) ^ 2 / 4 = ((4 * v ^ 2 - u ^ 2 : ℤ) : ℚ) / ((4 * v ^ 2 : ℤ) : ℚ) ∧
      IsCoprime (4 * v ^ 2 - u ^ 2) (4 * v ^ 2) := by
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv.ne'
  have hu4 : IsCoprime u 4 := by
    simpa using (isCoprime_odd_two hu2).pow_right (n := 2)
  have h : IsCoprime (u ^ 2) (4 * v ^ 2) :=
    (hu4.mul_right (huv.pow_right)).pow_left
  refine ⟨?_, ?_⟩
  · push_cast
    field_simp
  · have h' := isCoprime_sub_right h (dvd_refl (4 * v ^ 2))
    simpa only [neg_sub] using (isCoprime_right_neg h'.symm).symm

private theorem even_base {w v : ℤ} (hv : 0 < v) (hwv : IsCoprime w v) :
    1 - ((2 * w : ℤ) / (v : ℚ)) ^ 2 / 4 = ((v ^ 2 - w ^ 2 : ℤ) : ℚ) / ((v ^ 2 : ℤ) : ℚ) ∧
      IsCoprime (v ^ 2 - w ^ 2) (v ^ 2) := by
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv.ne'
  refine ⟨?_, ?_⟩
  · push_cast
    field_simp
    ring
  · have h' := isCoprime_sub_right (hwv.pow (m := 2)) (dvd_refl (v ^ 2))
    simpa only [neg_sub] using (isCoprime_right_neg h'.symm).symm

private theorem square_mod_two (a : ℤ) : (a ^ 2) % 2 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem no_primes_eq_one {a : ℤ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → False) : a = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show a.natAbs ≠ 1 by omega)
  exact h p hp (dvd_cast_iff.mpr hd)

theorem stays_twice {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (huv : IsCoprime u v) :
    support (twice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ)) ↔
      u = 1 ∨ u = 2 := by
  simp only [support, twice_discriminant]
  by_cases hu2 : (2 : ℤ) ∣ u
  · obtain ⟨w, hw⟩ := hu2
    have hwpos : 0 < w := by omega
    have hwv : IsCoprime w v := by
      rw [hw] at huv
      exact huv.of_mul_left_right
    have hv2 : ¬ (2 : ℤ) ∣ v := fun hv2 ↦
      no_common_prime huv Nat.prime_two ⟨w, hw⟩ hv2
    obtain ⟨he, hcop⟩ := even_base hv hwv
    have he' : 1 - ((u : ℚ) / (v : ℚ)) ^ 2 / 4 =
        ((v ^ 2 - w ^ 2 : ℤ) : ℚ) / ((v ^ 2 : ℤ) : ℚ) := hw.symm ▸ he
    have hnD : IsCoprime (v ^ 2 - w ^ 2) v := by
      have hn := isCoprime_sub_right (hwv.pow_left (m := 2))
        (dvd_pow (dvd_refl v) (by decide : 2 ≠ 0))
      simpa only [neg_sub] using (isCoprime_right_neg hn.symm).symm
    rw [he', support_fraction_step (by positivity) hv hcop hnD huv.pow_right huv,
      support_fraction (by positivity) hcop, Set.union_eq_left]
    constructor
    · intro h
      have hn (p : ℕ) (hp : p.Prime) (hwp : (p : ℤ) ∣ w) : False := by
        have hdp : (p : ℤ) ∣ u := hw ▸ dvd_mul_of_dvd_right hwp 2
        have hnp : (p : ℤ) ∣ v ^ 2 - w ^ 2 := (h ⟨hp, hdp⟩).2
        have hvp : (p : ℤ) ∣ v ^ 2 := by
          have hsum := dvd_add hnp (dvd_pow hwp (by decide : 2 ≠ 0))
          simpa using hsum
        exact no_common_prime hwv hp hwp ((prime_cast hp).dvd_of_dvd_pow hvp)
      exact Or.inr (by rw [hw, no_primes_eq_one hwpos hn]; decide)
    · rintro (h | h)
      · omega
      · intro p hp
        have hp2 : p = 2 := by
          have hd : p ∣ 2 := by simpa [h] using dvd_cast_iff.mp hp.2
          exact (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left hp.1.ne_one
        subst p
        refine ⟨Nat.prime_two, ?_⟩
        have hw1 : w = 1 := by omega
        have hv1 : v % 2 = 1 := by omega
        have hh := square_mod_two v
        rw [hw1]
        omega
  · obtain ⟨he, hcop⟩ := odd_base hv hu2 huv
    have hu4 : IsCoprime u 4 := by
      simpa using (isCoprime_odd_two hu2).pow_right (n := 2)
    have huD : IsCoprime u (4 * v ^ 2) := hu4.mul_right huv.pow_right
    have hnD : IsCoprime (4 * v ^ 2 - u ^ 2) v := by
      have hn := isCoprime_sub_right (huv.pow_left (m := 2))
        (dvd_mul_of_dvd_right (dvd_pow (dvd_refl v) (by decide : 2 ≠ 0)) 4)
      simpa only [neg_sub] using (isCoprime_right_neg hn.symm).symm
    rw [he, support_fraction_step (by positivity) hv hcop hnD huD huv,
      support_fraction (by positivity) hcop, Set.union_eq_left]
    constructor
    · intro h
      refine Or.inl (no_primes_eq_one hu fun p hp hd ↦ ?_)
      have hn : (p : ℤ) ∣ 4 * v ^ 2 - u ^ 2 := (h ⟨hp, hd⟩).2
      have hs : (p : ℤ) ∣ 4 * v ^ 2 := by
        simpa using dvd_add hn (dvd_pow hd (by decide : 2 ≠ 0))
      exact no_common_prime huD hp hd hs
    · rintro (h | h)
      · intro p hp
        have hd : p ∣ 1 := by simpa [h] using dvd_cast_iff.mp hp.2
        exact (hp.1.ne_one (Nat.dvd_one.mp hd)).elim
      · omega

private theorem cube_support {u v : ℤ} (hv : 0 < v) (huv : IsCoprime u v) :
    support (thrice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ)) ↔
      intSupport (u ^ 2 - v ^ 2) ⊆ support ((u : ℚ) / (v : ℚ)) := by
  let b := u ^ 2 - v ^ 2
  have hbq : ((u : ℚ) / (v : ℚ)) ^ 2 - 1 = (b : ℚ) / ((v ^ 2 : ℤ) : ℚ) := by
    have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv.ne'
    push_cast [b]
    field_simp
  have hbv : IsCoprime b v := isCoprime_sub_right (huv.pow_left (m := 2))
    (dvd_pow (dvd_refl v) (by decide : 2 ≠ 0))
  simp only [support, thrice_discriminant, hbq]
  by_cases hu2 : (2 : ℤ) ∣ u
  · obtain ⟨w, hw⟩ := hu2
    have hwv : IsCoprime w v := by
      rw [hw] at huv
      exact huv.of_mul_left_right
    obtain ⟨he, hcop⟩ := even_base hv hwv
    have he' : 1 - ((u : ℚ) / (v : ℚ)) ^ 2 / 4 =
        ((v ^ 2 - w ^ 2 : ℤ) : ℚ) / ((v ^ 2 : ℤ) : ℚ) := hw.symm ▸ he
    rw [he', support_fraction_step (by positivity) (by positivity) hcop hcop
          hbv.pow_right hbv.pow_right,
      support_fraction (by positivity) hcop, Set.union_eq_left]
  · obtain ⟨he, hcop⟩ := odd_base hv hu2 huv
    by_cases hv2 : (2 : ℤ) ∣ v
    · have hb2 : ¬ (2 : ℤ) ∣ b := by
        have huh := square_mod_two u
        have hvh := square_mod_two v
        dsimp [b]
        omega
      have hbd : IsCoprime b (4 * v ^ 2) := by
        have h4 : IsCoprime b 4 := by
          simpa using (isCoprime_odd_two hb2).pow_right (n := 2)
        exact h4.mul_right hbv.pow_right
      have hn := isCoprime_sub_right (huv.pow (m := 2) (n := 2))
        (dvd_mul_right (v ^ 2) 4)
      have hnv : IsCoprime (4 * v ^ 2 - u ^ 2) (v ^ 2) := by
        simpa only [neg_sub, mul_comm] using (isCoprime_right_neg hn.symm).symm
      rw [he, support_fraction_step (by positivity) (by positivity) hcop hnv
            hbd hbv.pow_right,
        support_fraction (by positivity) hcop, Set.union_eq_left]
    · have hn2 : ¬ (2 : ℤ) ∣ (4 * v ^ 2 - u ^ 2) := by
        have huh := square_mod_two u
        omega
      have hb2 : (2 : ℤ) ∣ b := by
        have huh := square_mod_two u
        have hvh := square_mod_two v
        dsimp [b]
        omega
      obtain ⟨c, hc⟩ := hb2
      have hf' : 1 - thrice ((u : ℚ) / (v : ℚ)) ^ 2 / 4 =
          ((((4 * v ^ 2 - u ^ 2) * c ^ 2 : ℤ) : ℚ)) / (((v ^ 6 : ℤ) : ℚ)) := by
        have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv.ne'
        rw [thrice_discriminant, he, hbq, hc]
        push_cast
        field_simp
        ring
      have hc2 : (2 : ℤ) ∣ c := by
        have hu4 : u ^ 2 % 4 = 1 := by
          rw [pow_two, Int.mul_emod]
          have hh : u % 4 = 1 ∨ u % 4 = 3 := by omega
          rcases hh with h | h <;> simp [h]
        have hv4 : v ^ 2 % 4 = 1 := by
          rw [pow_two, Int.mul_emod]
          have hh : v % 4 = 1 ∨ v % 4 = 3 := by omega
          rcases hh with h | h <;> simp [h]
        dsimp only [b] at hc
        omega
      have hcv : IsCoprime c v := by
        rw [hc] at hbv
        exact hbv.of_mul_left_right
      have hn := isCoprime_sub_right (huv.pow_left (m := 2))
        (dvd_mul_of_dvd_right (dvd_pow (dvd_refl v) (by decide : 2 ≠ 0)) 4)
      have hnv : IsCoprime (4 * v ^ 2 - u ^ 2) v := by
        simpa only [neg_sub] using (isCoprime_right_neg hn.symm).symm
      have hncv : IsCoprime ((4 * v ^ 2 - u ^ 2) * c ^ 2) (v ^ 6) :=
        (hnv.mul_left (hcv.pow_left)).pow_right
      rw [← hbq, ← thrice_discriminant, hf', support_fraction (by positivity) hncv, he,
        support_fraction (by positivity) hcop, support_mul_sq, Set.union_eq_left]
      constructor
      · intro h
        exact (hn2 (h ⟨Nat.prime_two, hc2⟩).2).elim
      · intro h
        exact (hn2 (h ⟨Nat.prime_two, ⟨c, hc⟩⟩).2).elim

private theorem prime_of_common_cube {u v : ℤ} (hv : 0 < v)
    (huv : IsCoprime u v) {p : ℕ} (hp : p.Prime)
    (hb : (p : ℤ) ∣ u ^ 2 - v ^ 2)
    (hs : p ∈ support ((u : ℚ) / (v : ℚ))) : p = 3 := by
  have hn : (p : ℤ) ∣ 4 * v ^ 2 - u ^ 2 := by
    by_cases hu2 : (2 : ℤ) ∣ u
    · obtain ⟨w, hw⟩ := hu2
      have hwv : IsCoprime w v := by
        rw [hw] at huv
        exact huv.of_mul_left_right
      obtain ⟨he, hc⟩ := even_base hv hwv
      have he' : 1 - ((u : ℚ) / (v : ℚ)) ^ 2 / 4 =
          ((v ^ 2 - w ^ 2 : ℤ) : ℚ) / ((v ^ 2 : ℤ) : ℚ) := hw.symm ▸ he
      rw [support, he', support_fraction (by positivity) hc] at hs
      rw [hw]
      have hh : 4 * v ^ 2 - (2 * w) ^ 2 = 4 * (v ^ 2 - w ^ 2) := by ring
      rw [hh]
      exact dvd_mul_of_dvd_right hs.2 4
    · obtain ⟨he, hc⟩ := odd_base hv hu2 huv
      rw [support, he, support_fraction (by positivity) hc] at hs
      exact hs.2
  have hsum : (p : ℤ) ∣ 3 * v ^ 2 := by
    convert dvd_add hb hn using 1; ring
  rcases (prime_cast hp).dvd_mul.mp hsum with h3 | hv2
  · have h3n : p ∣ 3 := by exact_mod_cast h3
    exact ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p h3n).resolve_left hp.ne_one
  · have hvp := (prime_cast hp).dvd_of_dvd_pow hv2
    have hup : (p : ℤ) ∣ u ^ 2 := by
      simpa using dvd_add hb (dvd_pow hvp (by decide : 2 ≠ 0))
    exact (no_common_prime huv hp ((prime_cast hp).dvd_of_dvd_pow hup) hvp).elim

private theorem three_in_support {u v : ℤ} (hv : 0 < v) (huv : IsCoprime u v)
    (h : (3 : ℤ) ∣ u + v) : 3 ∈ support ((u : ℚ) / (v : ℚ)) := by
  have hn : (3 : ℤ) ∣ 4 * v ^ 2 - u ^ 2 := by
    convert dvd_sub (show (3 : ℤ) ∣ 3 * v ^ 2 by exact dvd_mul_right 3 _)
      (dvd_mul_of_dvd_left h (u - v)) using 1; ring
  by_cases hu2 : (2 : ℤ) ∣ u
  · obtain ⟨w, hw⟩ := hu2
    have hwv : IsCoprime w v := by
      rw [hw] at huv
      exact huv.of_mul_left_right
    obtain ⟨he, hc⟩ := even_base hv hwv
    have he' : 1 - ((u : ℚ) / (v : ℚ)) ^ 2 / 4 =
        ((v ^ 2 - w ^ 2 : ℤ) : ℚ) / ((v ^ 2 : ℤ) : ℚ) := hw.symm ▸ he
    rw [support, he', support_fraction (by positivity) hc]
    rw [hw, show 4 * v ^ 2 - (2 * w) ^ 2 = 4 * (v ^ 2 - w ^ 2) by ring] at hn
    exact ⟨by decide, ((prime_cast (by decide : Nat.Prime 3)).dvd_mul.mp hn).resolve_left (by decide)⟩
  · obtain ⟨he, hc⟩ := odd_base hv hu2 huv
    rw [support, he, support_fraction (by positivity) hc]
    exact ⟨by decide, hn⟩

private theorem nat_three_pow {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 3) : ∃ e : ℕ, n = 3 ^ e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simpa using h1⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have hp3 := h p hp hd
    subst p
    obtain ⟨k, hk⟩ := hd
    have hkl : k < n := by omega
    have hkp : 0 < k := by omega
    obtain ⟨e, he⟩ := ih k hkl hkp fun q hq hqk ↦
      h q hq (hk ▸ dvd_mul_of_dvd_right hqk 3)
    exact ⟨e + 1, by rw [hk, he, pow_succ, mul_comm]⟩

theorem stays_thrice {u v : ℤ} (hu : 0 < u) (hv : 1 < v) (huv : IsCoprime u v) :
    support (thrice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ)) ↔
      |u - v| = 1 ∧ ∃ e : ℕ, 0 < e ∧ u + v = 3 ^ e := by
  rw [cube_support (by omega) huv]
  have hp1 : 1 < u + v := by omega
  have hspos : 0 < u + v := by omega
  constructor
  · intro h
    have hh (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ u ^ 2 - v ^ 2) : p = 3 :=
      prime_of_common_cube (by omega) huv hp hd (h ⟨hp, hd⟩)
    have factored : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    obtain ⟨e, he⟩ := nat_three_pow (n := (u + v).natAbs) (by omega)
      (fun p hp hd ↦ hh p hp (factored ▸ dvd_mul_of_dvd_left (dvd_cast_iff.mpr hd) _))
    have hes : u + v = (3 : ℤ) ^ e := by
      have he' : ((u + v).natAbs : ℤ) = (3 : ℤ) ^ e := by exact_mod_cast he
      simpa [Int.natAbs_of_nonneg hspos.le] using he'
    have hepos : 0 < e := by
      by_contra! hle
      have hez : e = 0 := by omega
      rw [hez, pow_zero] at hes
      omega
    have h3sum : (3 : ℤ) ∣ u + v := by
      rw [hes]
      exact dvd_pow (dvd_refl 3) hepos.ne'
    have hn (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ |u - v|) : False := by
      have hd' : (p : ℤ) ∣ u - v := by
        rcases abs_cases (u - v) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rwa [heq] at hd
        · rwa [heq, dvd_neg] at hd
      have hp3 := hh p hp (factored ▸ dvd_mul_of_dvd_right hd' _)
      subst p
      have hu3 : (3 : ℤ) ∣ u := by omega
      have hv3 : (3 : ℤ) ∣ v := by omega
      exact no_common_prime huv (by decide : Nat.Prime 3) hu3 hv3
    have hapos : 0 < |u - v| := by
      apply abs_pos.mpr
      intro huve
      have hEq : u = v := by omega
      subst u
      obtain ⟨a, b, h⟩ := huv
      have hd : v ∣ (1 : ℤ) := ⟨a + b, by linear_combination -h⟩
      have hp := Int.eq_one_of_dvd_one (show 0 ≤ v by omega) hd
      omega
    exact ⟨no_primes_eq_one hapos hn, e, hepos, hes⟩
  · rintro ⟨ha, e, he, hsum⟩ p ⟨hp, hd⟩
    have factored : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    rw [factored] at hd
    rcases (prime_cast hp).dvd_mul.mp hd with hs | hv'
    · have h3sum : (3 : ℤ) ∣ u + v := by
        rw [hsum]
        exact dvd_pow (dvd_refl 3) he.ne'
      rw [hsum] at hs
      have hd3 : p ∣ 3 := by exact_mod_cast (prime_cast hp).dvd_of_dvd_pow hs
      have hp3 : p = 3 :=
        ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p hd3).resolve_left hp.ne_one
      subst p
      exact three_in_support (by omega) huv h3sum
    · have hd1 : (p : ℤ) ∣ (1 : ℤ) := by
        rw [← ha]
        rcases abs_cases (u - v) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]
          exact hv'
        · rw [heq, dvd_neg]
          exact hv'
      have hd1n : p ∣ 1 := by exact_mod_cast hd1
      exact (hp.ne_one (Nat.dvd_one.mp hd1n)).elim

theorem twice_and_thrice {u v : ℤ} (hu : 0 < u) (hv : 1 < v)
    (huv : IsCoprime u v)
    (h₂ : support (twice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ)))
    (h₃ : support (thrice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ))) :
    u = 1 ∧ v = 2 := by
  obtain ⟨ha, e, he, hsum⟩ := (stays_thrice hu hv huv).mp h₃
  have ha' := (abs_le.mp ha.le)
  rcases (stays_twice hu (by omega) huv).mp h₂ with h | h
  · omega
  · have hv3 : v = 2 ∨ v = 3 := by omega
    rcases hv3 with h2 | h3
    · subst u v
      exact (no_common_prime huv Nat.prime_two (dvd_refl 2) (dvd_refl 2)).elim
    · subst u v
      cases e with
      | zero => omega
      | succ e =>
        rw [pow_succ] at hsum
        omega

private theorem coprime_square_step {u v : ℤ} (huv : IsCoprime u v) :
    IsCoprime (2 * v ^ 2 - u ^ 2) (v ^ 2) := by
  have h := isCoprime_sub_right (huv.pow (m := 2) (n := 2)) (dvd_mul_left (v ^ 2) 2)
  simpa only [neg_sub] using (isCoprime_right_neg h.symm).symm

private theorem coprime_cube_step {u v : ℤ} (huv : IsCoprime u v) :
    IsCoprime (u * (3 * v ^ 2 - u ^ 2)) (v ^ 3) := by
  have h := isCoprime_sub_right (huv.pow_left (m := 2))
    (dvd_mul_of_dvd_right (dvd_pow (dvd_refl v) (by decide : 2 ≠ 0)) 3)
  have h' : IsCoprime (3 * v ^ 2 - u ^ 2) v := by
    simpa only [neg_sub] using (isCoprime_right_neg h.symm).symm
  exact (huv.mul_left h').pow_right

theorem repeat_twice_then_small {u v : ℤ} (hu : 0 < u) (hv : 1 < v)
    (huv : IsCoprime u v)
    (h₂ : support (twice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ))) :
    support (twice (twice ((u : ℚ) / (v : ℚ)))) ≠ support (twice ((u : ℚ) / (v : ℚ))) ∧
    support (thrice (twice ((u : ℚ) / (v : ℚ)))) ≠ support (twice ((u : ℚ) / (v : ℚ))) := by
  let a := 2 * v ^ 2 - u ^ 2
  let b := v ^ 2
  have hsmall := (stays_twice hu (by omega) huv).mp h₂
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hf : twice ((u : ℚ) / (v : ℚ)) = -((a : ℚ) / (b : ℚ)) := by
    unfold twice
    push_cast [a, b]
    field_simp
    ring
  have hb : 1 < b := by
    dsimp [b]
    nlinarith
  have ha : 2 < a := by
    have hv4 : 4 ≤ v ^ 2 := by nlinarith
    rcases hsmall with h | h <;> simp [a, h] <;> linarith
  have hab : IsCoprime a b := coprime_square_step huv
  have htt (y : ℚ) : twice (-y) = twice y := by simp [twice]
  have htc (y : ℚ) : thrice (-y) = -(thrice y) := by
    unfold thrice
    ring
  rw [hf, htt, htc, support_neg, support_neg]
  constructor
  · intro h
    have ht := (stays_twice (show 0 < a by omega) (show 0 < b by omega) hab).mp h
    omega
  · intro h
    obtain ⟨_, e, he, hs⟩ := (stays_thrice (show 0 < a by omega) hb hab).mp h
    have hd : (3 : ℤ) ∣ a + b := by
      rw [hs]
      exact dvd_pow (dvd_refl 3) he.ne'
    dsimp only [a, b] at hd
    have hd' : (3 : ℤ) ∣ u ^ 2 := by
      have hd0 := dvd_sub (dvd_mul_right (3 : ℤ) (v ^ 2)) hd
      convert hd0 using 1; ring
    have hu3 := (prime_cast (by decide : Nat.Prime 3)).dvd_of_dvd_pow hd'
    omega

theorem repeat_thrice_then_thrice {u v : ℤ} (hu : 0 < u) (hv : 1 < v)
    (huv : IsCoprime u v)
    (h₃ : support (thrice ((u : ℚ) / (v : ℚ))) = support ((u : ℚ) / (v : ℚ))) :
    support (thrice (thrice ((u : ℚ) / (v : ℚ)))) ≠ support (thrice ((u : ℚ) / (v : ℚ))) := by
  let a := u * (3 * v ^ 2 - u ^ 2)
  let b := v ^ 3
  obtain ⟨ha, e, he, hs⟩ := (stays_thrice hu hv huv).mp h₃
  have hdiff := abs_le.mp ha.le
  have hu_le : u ≤ v + 1 := by omega
  have hsq : u ^ 2 ≤ (v + 1) ^ 2 := by gcongr
  have hb : 1 < b := by
    dsimp [b]
    have h1 : 2 ≤ v := by omega
    have hh := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) h1 3
    norm_num at hh
    omega
  have hap : 0 < a := by
    dsimp [a]
    exact mul_pos hu (by nlinarith)
  have hab : IsCoprime a b := coprime_cube_step huv
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hf : thrice ((u : ℚ) / (v : ℚ)) = -((a : ℚ) / (b : ℚ)) := by
    unfold thrice
    push_cast [a, b]
    field_simp
    ring
  have htc (y : ℚ) : thrice (-y) = -(thrice y) := by
    unfold thrice
    ring
  rw [hf, htc, support_neg, support_neg]
  intro h
  obtain ⟨_, f, hfpos, hsf⟩ := (stays_thrice hap hb hab).mp h
  have h3 : (3 : ℤ) ∣ a + b := by
    rw [hsf]
    exact dvd_pow (dvd_refl 3) hfpos.ne'
  have h3' : (3 : ℤ) ∣ u + v := by
    rw [hs]
    exact dvd_pow (dvd_refl 3) he.ne'
  obtain ⟨k, hk⟩ := h3'
  have hsum3 : (3 : ℤ) ∣ a + b + v ^ 3 := by
    refine ⟨u * v ^ 2 + v ^ 3 - k * (u ^ 2 - u * v + v ^ 2), ?_⟩
    dsimp [a, b]
    linear_combination -(u ^ 2 - u * v + v ^ 2) * hk
  have hv3pow : (3 : ℤ) ∣ v ^ 3 := by simpa using dvd_sub hsum3 h3
  have hv3 := (prime_cast (by decide : Nat.Prime 3)).dvd_of_dvd_pow hv3pow
  have hu3 : (3 : ℤ) ∣ u := by omega
  exact no_common_prime huv (by decide : Nat.Prime 3) hu3 hv3

/-- Twice the fifth Chebyshev evaluation at half the input. -/
def fivefold (y : ℚ) : ℚ := y ^ 5 - 5 * y ^ 3 + 5 * y

theorem exceptional_steps :
    support (twice (1 / 2)) = support (1 / 2) ∧
    support (thrice (1 / 2)) = support (1 / 2) ∧
    support (fivefold (1 / 2)) = support (1 / 2) ∧
    support (fivefold (3 / 2)) ≠ support (3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (stays_twice (u := 1) (v := 2) (by decide) (by decide)
      (isCoprime_one_left)).mpr (Or.inl rfl)
  · exact (stays_thrice (u := 1) (v := 2) (by decide) (by decide)
      (isCoprime_one_left)).mpr ⟨by decide, 1, by decide, by decide⟩
  · unfold support ratSupport
    have h1 : (1 - (1 / 2 : ℚ) ^ 2 / 4).num = 15 := by norm_num [fivefold]
    have h5 : (1 - (fivefold (1 / 2)) ^ 2 / 4).num = 375 := by norm_num [fivefold]
    rw [h1, h5, show (375 : ℤ) = 15 * 5 ^ 2 by decide, support_mul_sq, Set.union_eq_left]
    intro p hp
    exact ⟨hp.1, dvd_trans hp.2 (by decide : (5 : ℤ) ∣ 15)⟩
  · unfold support ratSupport
    have h1 : (1 - (3 / 2 : ℚ) ^ 2 / 4).num = 7 := by norm_num [fivefold]
    have h5 : (1 - (fivefold (3 / 2)) ^ 2 / 4).num = 847 := by norm_num [fivefold]
    rw [h1, h5]
    intro h
    have hp : 11 ∈ intSupport 847 := ⟨by decide, by decide⟩
    rw [h] at hp
    exact (by decide : ¬ (11 : ℤ) ∣ 7) hp.2

end LSE.Circle
