/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

/-! # Coordinates and statement of the elementary classification -/

namespace LSE

def primeSupport (x : ℚ) (p : ℕ) : Prop := p.Prime ∧ p ∣ x.num.natAbs


def tracePolynomial {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n + 2 => x * tracePolynomial x (n + 1) - tracePolynomial x n

def rootQuotient {R : Type*} [CommRing R] [Algebra ℚ R] (e : ℚ) (a : R) : R :=
  a ^ 2 * algebraMap ℚ R e⁻¹

def orbitDiscriminant (t e : ℚ) (j : ℕ) : ℚ := (2 - tracePolynomial (t ^ 2 / e - 2) j) / 4

def orbitSupport (t e : ℚ) (j : ℕ) : Set ℕ := {p | primeSupport (orbitDiscriminant t e j) p}

def powerInvariant (t e : ℚ) (h : ℕ) : ℚ := tracePolynomial (t^2/e-2) h + 2

def shapeNumerator (w : ℚ) : ℕ := w.num.natAbs

def shapeDenominator (w : ℚ) : ℤ := if w < 0 then -(w.den : ℤ) else w.den

def realFirstFiber (A : ℕ) (B : ℤ) : Set ℕ :=
  {i | i=1 ∨ (i=2 ∧ B<0 ∧ (A=1 ∨ A=2 ∨ A=4)) ∨
       (i=3 ∧ (∃ k : ℕ, (A:ℤ)-B=3^k ∨ (A:ℤ)-B=2*3^k)) ∨ (i=5 ∧ A=1 ∧ B= -1)}

namespace Circle

def mobiusRatio (y : ℚ) : ℚ := (2-y)/(2+y)

def mobiusPair (y : ℚ) : ℤ × ℤ := ((mobiusRatio y).num,(mobiusRatio y).den)

end Circle
def circularRelativeTest (y : ℚ) (g k : ℕ) : Prop :=
  let z := |tracePolynomial y g|
  let a := (Circle.mobiusPair z).1
  let b := (Circle.mobiusPair z).2
  k = 1 ∨ (k = 2 ∧ (b-a = 1 ∨ b-a = 2)) ∨
    (k = 3 ∧ 3*a ≠ b ∧ ∃ l : ℕ, 0 < l ∧
      ((3*b-a : ℤ):ℚ)/((|3*a-b| : ℤ):ℚ) = (3:ℚ)^l) ∨
    (k = 5 ∧ (a,b)=(3,5))

def exceptionalIndices : Finset ℕ := {1,2,3,5}


def tripleFiberFamilyDenominator (k : ℕ) : ℕ := 3^(k+2)-1

end LSE

namespace LSE


/-- The real and circular fibers and the powered-step bound of Theorem 1.1. -/
structure Classification (t e : ℚ) : Prop where
  square_class : (∃ y : ℚ, 0 < y ∧ t^2/e=y^2) ↔ (∃ r : ℚ, 0 < r ∧ e=r^2)
  real_family :
    Function.Injective (fun k : ℕ ↦ (1:ℚ) / -(tripleFiberFamilyDenominator k:ℚ)) ∧
    ∀ k j : ℕ, 0 < j →
      (orbitSupport 1 (-(tripleFiberFamilyDenominator k:ℚ)) 1 =
        orbitSupport 1 (-(tripleFiberFamilyDenominator k:ℚ)) j ↔ j ∈ ({1,2,3}:Set ℕ))
  real_pairs : 4*e < t^2 → ∀ {i j : ℕ}, 0 < i → 0 < j →
    let w := t^2/e
    let F := realFirstFiber (shapeNumerator w) (shapeDenominator w)
    (orbitSupport t e i = orbitSupport t e j ↔ i=j ∨ i∈F ∧ j∈F)
  circle_parameter : t^2 < 4*e → ∀ {y : ℚ}, 0 < y → t^2/e=y^2 → y < 2 ∧ y ≠ 1
  circle_relative : t^2 < 4*e → ∀ {y : ℚ}, 0 < y → t^2/e=y^2 →
    ∀ {g k : ℕ}, 0 < g → 0 < k →
    (orbitSupport t e (g*k) = orbitSupport t e g ↔ circularRelativeTest y g k)
  circle_pairs : t^2 < 4*e → ∀ {y : ℚ}, 0 < y → t^2/e=y^2 →
    ∀ {i j : ℕ}, 0 < i → 0 < j →
    let d := i.gcd j
    (orbitSupport t e i = orbitSupport t e j ↔
      circularRelativeTest y d (i/d) ∧ circularRelativeTest y d (j/d))
  circle_multiplicity : t^2 < 4*e → ∀ {y : ℚ}, 0 < y → t^2/e=y^2 → ∀ S : Set ℕ,
    let F := {j : ℕ | 0 < j ∧ orbitSupport t e j = S}
    F.encard ≤ 2 ∨ (F = (↑exceptionalIndices : Set ℕ) ∧ y=1/2 ∧ S=({3,5}:Set ℕ))
  circle_exception : t^2/e=(1/2:ℚ)^2 → ∀ {j : ℕ}, 0 < j →
    (orbitSupport t e j=({3,5}:Set ℕ) ↔ j∈exceptionalIndices)
  circle_primitive : t^2 < 4*e → ∀ {h : ℕ}, 0 < h →
    let w := powerInvariant t e h
    tracePolynomial (t^2/e-2) h = (shapeNumerator w:ℚ)/w.den-2 ∧
      0 < shapeNumerator w ∧ shapeNumerator w < 4*w.den ∧
      2≤w.den ∧ (shapeNumerator w).Coprime w.den
  even_prime : t^2 < 4*e → ∀ {h p : ℕ}, 0 < h → p.Prime → 5≤p →
    (orbitSupport t e ((2*h)*p) = orbitSupport t e (2*h) ↔
      p=5 ∧ h=1 ∧ (t^2/e=3/2 ∨ t^2/e=5/2))
  coprime_prime : t^2 < 4*e → ∀ {q h m : ℕ}, 0 < h → 3≤q →
    (2*m+1).Prime → 5≤2*m+1 → q.Coprime (2*m+1) →
    q*(2*m+1) ≤ (powerInvariant t e h).den^m →
    orbitSupport t e ((q*h)*(2*m+1)) ≠ orbitSupport t e (q*h)
  small_source : t^2 < 4*e → ∀ {q h m : ℕ}, 0 < h → 2≤q → q≤13 →
    (2*m+1).Prime → 17≤2*m+1 →
    orbitSupport t e ((q*h)*(2*m+1)) ≠ orbitSupport t e (q*h)
  cube_source : t^2 < 4*e → ∀ {h m : ℕ}, 0 < h → (2*m+1).Prime → 11≤2*m+1 →
    orbitSupport t e ((3*h)*(2*m+1)) ≠ orbitSupport t e (3*h)

end LSE
