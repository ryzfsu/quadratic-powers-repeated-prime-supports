/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Circle.Fibers
public import LSE.Arithmetic.Orbits
public import LSE.Real.SquareNormRigidity

@[expose] public section

set_option warningAsError true

namespace LSE

private theorem orbitSupport_abs (t e : ℚ) (j : ℕ) :
    orbitSupport |t| e j = orbitSupport t e j := by
  simp only [orbitSupport, orbitDiscriminant, sq_abs]

private theorem prime_dvd_three_or_five {p : ℕ} (hp : p.Prime) :
    p ∣ 3 * 5 ↔ p = 3 ∨ p = 5 := by
  rw [hp.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 3),
    Nat.dvd_prime (by decide : Nat.Prime 5)]
  simp only [hp.ne_one, false_or]

/-- The circular exception has prime support \(\{3,5\}\) at each of its four indices. -/
theorem orbitSupport_circular_exception {t : ℚ} (ht : |t| = 1 / 2)
    {j : ℕ} (hj : j ∈ exceptionalIndices) :
    orbitSupport t 1 j = ({3, 5} : Set ℕ) := by
  rw [← orbitSupport_abs, ht]
  have hnum :
      (orbitDiscriminant (1 / 2) 1 j).num.natAbs = 3 * 5 ∨
        (orbitDiscriminant (1 / 2) 1 j).num.natAbs = 3 ^ 3 * 5 ∨
        (orbitDiscriminant (1 / 2) 1 j).num.natAbs = 3 * 5 ^ 3 := by
    simp only [exceptionalIndices, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide +kernel
  ext p
  change p.Prime ∧ p ∣ (orbitDiscriminant (1 / 2) 1 j).num.natAbs ↔
    p ∈ ({3, 5} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hd⟩
    apply (prime_dvd_three_or_five hp).mp
    rcases hnum with hn | hn | hn
    · rwa [hn] at hd
    · rw [hn, hp.dvd_mul] at hd
      exact hp.dvd_mul.mpr (hd.imp hp.dvd_of_dvd_pow id)
    · rw [hn, hp.dvd_mul] at hd
      exact hp.dvd_mul.mpr (hd.imp id hp.dvd_of_dvd_pow)
  · rintro (rfl | rfl) <;> refine ⟨by decide, ?_⟩
    all_goals rcases hnum with hn | hn | hn <;> (rw [hn]; decide)

/-- The norm-minus-one exception has prime support \(\{5\}\) at each of its four indices. -/
theorem orbitSupport_negative_exception {t : ℚ} (ht : |t| = 1)
    {j : ℕ} (hj : j ∈ exceptionalIndices) :
    orbitSupport t (-1) j = ({5} : Set ℕ) := by
  rw [← orbitSupport_abs, ht]
  have hnum :
      (orbitDiscriminant 1 (-1) j).num.natAbs = 5 ∨
        (orbitDiscriminant 1 (-1) j).num.natAbs = 5 ^ 3 := by
    simp only [exceptionalIndices, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide +kernel
  ext p
  change p.Prime ∧ p ∣ (orbitDiscriminant 1 (-1) j).num.natAbs ↔
    p ∈ ({5} : Set ℕ)
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hd⟩
    apply ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp ?_).resolve_left hp.ne_one
    rcases hnum with hn | hn
    · rwa [hn] at hd
    · rw [hn] at hd
      exact hp.dvd_of_dvd_pow hd
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rcases hnum with hn | hn
    · exact hn.symm ▸ dvd_refl 5
    · rw [hn]
      decide


private theorem three_equal_of_ordered {S : ℕ → Set ℕ} {P : Set ℕ → Prop}
    (ordered : ∀ {a b c : ℕ}, 0 < a → a < b → b < c → S a = S b → S a = S c → P (S a))
    {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hSij : S i = S j) (hSik : S i = S k) :
    P (S i) := by
  rcases (show (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) by omega) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ordered hi h₁ h₂ hSij hSik
  · exact ordered hi h₁ h₂ hSik hSij
  · exact hSij ▸ ordered hj h₁ h₂ hSij.symm (hSij.symm.trans hSik)
  · exact hSij ▸ ordered hj h₁ h₂ (hSij.symm.trans hSik) hSij.symm
  · exact hSik ▸ ordered hk h₁ h₂ hSik.symm (hSik.symm.trans hSij)
  · exact hSik ▸ ordered hk h₁ h₂ (hSik.symm.trans hSij) hSik.symm


private theorem orbitSupport_negative_coordinates {t : ℚ} {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (ht : |t| = (u : ℚ) / v) (j : ℕ) :
    orbitSupport t (-1) j = LSE.negativeSquareSupport u v j := by
  change traceSupport (t ^ 2 / (-1) - 2) j = _
  rw [show t ^ 2 / (-1) - 2 = -((u : ℚ) ^ 2) / (v : ℚ) ^ 2 - 2 by
    rw [← sq_abs t, ht, div_pow]
    ring]
  exact LSE.traceSupport_negativeSquare hu hv j

/-- At the circular exception, the positive indices of support \(\{3,5\}\) are
exactly \(1,2,3,5\). -/
theorem orbitSupport_circular_exception_iff {t : ℚ} (ht : |t| = 1 / 2)
    {j : ℕ} (hj : 0 < j) :
    orbitSupport t 1 j = ({3, 5} : Set ℕ) ↔ j ∈ exceptionalIndices := by
  have h1 := orbitSupport_circular_exception ht (j := 1) (by decide)
  rw [← h1, ← orbitSupport_abs t 1 j, ← orbitSupport_abs t 1 1, ht]
  change traceSupport ((1 / 2 : ℚ) ^ 2 / 1 - 2) j =
    traceSupport ((1 / 2 : ℚ) ^ 2 / 1 - 2) 1 ↔ j ∈ exceptionalIndices
  simpa only [div_one, exceptionalIndices] using Circle.exceptional_fiber hj

/-- At the negative unit exception, the positive indices of support \(\{5\}\) are
exactly \(1,2,3,5\). -/
theorem orbitSupport_negative_exception_iff {t : ℚ} (ht : |t| = 1)
    {j : ℕ} (hj : 0 < j) :
    orbitSupport t (-1) j = ({5} : Set ℕ) ↔ j ∈ exceptionalIndices := by
  refine ⟨?_, orbitSupport_negative_exception ht⟩
  intro h
  by_cases hfirst : j = 1
  · subst j
    decide
  have hi : 0 < (1 : ℕ) := by decide
  have hlt : 1 < j := by omega
  have h1 := orbitSupport_negative_exception ht (j := 1) (by decide)
  have hcoords (n : ℕ) : orbitSupport t (-1) n = LSE.negativeSquareSupport 1 1 n :=
    orbitSupport_negative_coordinates (by decide) (by decide) (by simpa using ht) n
  have hn := (hcoords 1).symm.trans (h1.trans (h.symm.trans (hcoords j)))
  rcases (LSE.negativeSquare_collisions (by decide) (by decide) (by decide) hi hlt).mp hn with
    ⟨_, rfl, _⟩ | ⟨_, _, _, hjGold⟩
  · decide
  · exact hjGold

private theorem orbitSupport_three_equal_ordered {t e : ℚ} (ha : quotientAperiodic t e)
    (he : e = 1 ∨ e = -1) {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hSij : orbitSupport t e i = orbitSupport t e j)
    (hSik : orbitSupport t e i = orbitSupport t e k) :
    (e = 1 ∧ |t| = 1 / 2 ∧ orbitSupport t e i = ({3, 5} : Set ℕ)) ∨
      (e = -1 ∧ |t| = 1 ∧ orbitSupport t e i = ({5} : Set ℕ)) := by
  obtain ⟨ht, htone⟩ := signedUnit_trace_bounds ha
  rcases he with rfl | rfl
  · have hypos : 0 < |t| := abs_pos.mpr ht
    by_cases hcirc : |t| < 2
    · have hS (n : ℕ) : orbitSupport t 1 n = traceSupport (|t| ^ 2 - 2) n := by
        change traceSupport (t ^ 2 / 1 - 2) n = _
        rw [div_one, sq_abs]
      rw [hS, hS] at hSij hSik
      obtain ⟨hex, hsupport⟩ :=
        Circle.circle_three_collision hypos hcirc (htone rfl).1 hi hij hjk hSij hSik
      exact Or.inl ⟨rfl, hex,
        (hS i).trans (hsupport.trans ((hS 1).symm.trans
          (orbitSupport_circular_exception hex (by decide))))⟩
    · have hreal : 2 < |t| := lt_of_le_of_ne (not_lt.mp hcirc) (htone rfl).2.symm
      have hsq : 4 * (1 : ℚ) ^ 2 < t ^ 2 := by
        have hm := mul_self_lt_mul_self (by norm_num : (0 : ℚ) ≤ 2) hreal
        nlinarith [sq_abs t]
      have hS : orbitSupport t ((1 : ℚ) ^ 2) i = orbitSupport t ((1 : ℚ) ^ 2) j := by
        simpa using hSij
      have h := (LSE.positiveReal_square_orbitSupport_eq_iff (by norm_num : (0 : ℚ) < 1)
        hsq hi (hi.trans hij)).mp hS
      exact (hij.ne h).elim
  · obtain ⟨u, v, hu, hv, hcop, hfrac⟩ := trace_coordinates ht
    have hn : LSE.negativeSquareSupport u v i = LSE.negativeSquareSupport u v k := by
      simpa only [orbitSupport_negative_coordinates hu hv hfrac] using hSik
    rcases (LSE.negativeSquare_collisions hu hv hcop hi (hij.trans hjk)).mp hn with
      ⟨_, hk, _⟩ | ⟨rfl, rfl, hiGold, _⟩
    · omega
    · have hgold : |t| = 1 := by simpa using hfrac
      exact Or.inr ⟨rfl, hgold, orbitSupport_negative_exception hgold hiGold⟩

/-- Three distinct positive indices with a common support can occur only on one of
the two four-member exceptional fibers on the signed-unit locus. -/
theorem orbitSupport_three_equal {t e : ℚ} (ha : quotientAperiodic t e)
    (he : e = 1 ∨ e = -1) {i j k : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hSij : orbitSupport t e i = orbitSupport t e j)
    (hSik : orbitSupport t e i = orbitSupport t e k) :
    (e = 1 ∧ |t| = 1 / 2 ∧ orbitSupport t e i = ({3, 5} : Set ℕ) ∨
      e = -1 ∧ |t| = 1 ∧ orbitSupport t e i = ({5} : Set ℕ)) ∧
      i ∈ exceptionalIndices ∧ j ∈ exceptionalIndices ∧ k ∈ exceptionalIndices := by
  have hm := three_equal_of_ordered
    (P := fun S => (e = 1 ∧ |t| = 1 / 2 ∧ S = ({3, 5} : Set ℕ)) ∨
      (e = -1 ∧ |t| = 1 ∧ S = ({5} : Set ℕ)))
    (orbitSupport_three_equal_ordered ha he) hi hj hk hij hik hjk hSij hSik
  refine ⟨hm, ?_⟩
  rcases hm with ⟨rfl, ht, hs⟩ | ⟨rfl, ht, hs⟩
  · exact ⟨(orbitSupport_circular_exception_iff ht hi).mp hs,
      (orbitSupport_circular_exception_iff ht hj).mp (hSij.symm.trans hs),
      (orbitSupport_circular_exception_iff ht hk).mp (hSik.symm.trans hs)⟩
  · exact ⟨(orbitSupport_negative_exception_iff ht hi).mp hs,
      (orbitSupport_negative_exception_iff ht hj).mp (hSij.symm.trans hs),
      (orbitSupport_negative_exception_iff ht hk).mp (hSik.symm.trans hs)⟩

/-- The signed-unit support fibers have size at most two except for the two stated
four-index fibers, with their prime supports specified. -/
theorem orbitSupport_multiplicity {t e : ℚ} (ha : quotientAperiodic t e)
    (he : e = 1 ∨ e = -1) (S : Set ℕ) :
    let F := {j : ℕ | 0 < j ∧ orbitSupport t e j = S}
    F.encard ≤ 2 ∨
      (F = (↑exceptionalIndices : Set ℕ) ∧
        ((e = 1 ∧ |t| = 1 / 2 ∧ S = ({3, 5} : Set ℕ)) ∨
          (e = -1 ∧ |t| = 1 ∧ S = ({5} : Set ℕ)))) := by
  dsimp only
  let F := {j : ℕ | 0 < j ∧ orbitSupport t e j = S}
  change F.encard ≤ 2 ∨ _
  by_cases hsmall : F.encard ≤ 2
  · exact Or.inl hsmall
  right
  have hlt : (2 : ℕ∞) < F.encard := lt_of_not_ge hsmall
  have h1 : (1 : ℕ∞) < F.encard := lt_trans (by norm_num) hlt
  obtain ⟨i, hi, _⟩ := Set.exists_ne_of_one_lt_encard h1 0
  obtain ⟨j, hj, hji⟩ := Set.exists_ne_of_one_lt_encard h1 i
  have hthird : ∃ k ∈ F, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hsub : F ⊆ (↑({i, j} : Finset ℕ) : Set ℕ) := by
      intro k hk
      by_cases heq : k = i
      · simp [heq]
      · have heqj := h k hk heq
        simp [heqj]
    apply hsmall
    exact (Set.encard_le_encard hsub).trans (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Finset.card_le_two (a := i) (b := j))
  obtain ⟨k, hk, hki, hkj⟩ := hthird
  have hc := (orbitSupport_three_equal ha he hi.1 hj.1 hk.1 hji.symm hki.symm hkj.symm
    (hi.2.trans hj.2.symm) (hi.2.trans hk.2.symm)).1
  have hx : (e = 1 ∧ |t| = 1 / 2 ∧ S = ({3, 5} : Set ℕ)) ∨
      (e = -1 ∧ |t| = 1 ∧ S = ({5} : Set ℕ)) := by
    rwa [hi.2] at hc
  refine ⟨?_, hx⟩
  have hpositive {n : ℕ} (hn : n ∈ exceptionalIndices) : 0 < n := by
    simp only [exceptionalIndices, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  ext n
  change (0 < n ∧ orbitSupport t e n = S) ↔ n ∈ exceptionalIndices
  rcases hx with ⟨rfl, ht, rfl⟩ | ⟨rfl, ht, rfl⟩
  · exact ⟨fun h => (orbitSupport_circular_exception_iff ht h.1).mp h.2,
      fun h => ⟨hpositive h, orbitSupport_circular_exception ht h⟩⟩
  · exact ⟨fun h => (orbitSupport_negative_exception_iff ht h.1).mp h.2,
      fun h => ⟨hpositive h, orbitSupport_negative_exception ht h⟩⟩

end LSE
