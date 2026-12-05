/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import LSE.Arithmetic.TraceSupport

@[expose] public section

set_option warningAsError true

namespace LSE

variable {α : Type*} {S : ℕ → Set α}

/-- On each positive divisibility interval with equal endpoint supports, all intermediate
supports equal the endpoints. -/
theorem support_interval (hmono : ∀ i j, 0 < i → i ∣ j → S i ⊆ S j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) (hbc : b ∣ c)
    (heq : S a = S c) : S a = S b ∧ S b = S c := by
  have h₁ := hmono a b ha hab
  have h₂ := hmono b c hb hbc
  exact ⟨Set.Subset.antisymm h₁ (heq ▸ h₂), Set.Subset.antisymm h₂ (heq ▸ h₁)⟩

/-- Every nontrivial relative index has a last prime step in the same fiber. -/
theorem support_last_prime_step (hmono : ∀ i j, 0 < i → i ∣ j → S i ⊆ S j)
    {g k : ℕ} (hg : 0 < g) (hk : 1 < k) (heq : S g = S (g*k)) :
    ∃ t p, p.Prime ∧ 0 < t ∧ k=t*p ∧ S g = S (g*t) ∧ S (g*t) = S ((g*t)*p) := by
  have hp : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd k
  have htpos : 0 < t := by
    by_contra! hz
    have hzero : t = 0 := Nat.eq_zero_of_le_zero hz
    rw [hzero, Nat.mul_zero] at ht
    omega
  have hkt : k=t*k.minFac := ht.trans (Nat.mul_comm _ _)
  rw [hkt, ←Nat.mul_assoc] at heq
  have hmid := support_interval hmono hg (Nat.mul_pos hg htpos) (dvd_mul_right g t)
    (dvd_mul_right (g*t) k.minFac) heq
  exact ⟨t,k.minFac,hp,htpos,hkt,hmid⟩

/-- For a least index g, an actual collision at relative k>1 must itself be prime
if no strict multiple of g admits a further prime preservation in that fiber. -/
theorem support_relative_index_prime (hmono : ∀ i j, 0 < i → i ∣ j → S i ⊆ S j)
    {g k : ℕ} (hg : 0 < g) (hk : 1 < k) (heq : S g=S (g*k))
    (hstop : ∀ t p, 1 < t → p.Prime → S g=S (g*t) → S (g*t)≠S ((g*t)*p)) :
    k.Prime := by
  obtain ⟨t,p,hp,ht,hkt,hstart,hend⟩ := support_last_prime_step hmono hg hk heq
  have htone : t=1 := by by_contra h; exact hstop t p (by omega) hp hstart hend
  simpa only [hkt, htone, Nat.one_mul] using hp

end LSE
