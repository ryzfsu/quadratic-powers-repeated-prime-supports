/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # Challenge for Theorem 1.1

Two roots have rational sum `t`, nonzero rational product `e` and a ratio of
infinite order. `D n` is the set of primes dividing the reduced numerator of
`1 - V_n^2 / (4 e^n)`, where `V_n` is the `n`-th power sum, and
`w = t^2 / e = A / B` in lowest terms with `A > 0`.

* Real or split pairs (`t^2 > 4e`): for positive `i, j`, `D i = D j` exactly
  when `i = j` or both lie in the fiber of index 1, a subset of `{1, 2, 3, 5}`
  determined by `A` and `B` (2 iff `B < 0` and `A ∈ {1, 2, 4}`; 3 iff `A - B`
  is `3^l` or `2 * 3^l`; 5 iff `(A, B) = (1, -1)`). The pairs `t = 1`,
  `e = 1 - 3^(k+2)` have pairwise distinct `w` and first fiber `{1, 2, 3}`.
* Circular pairs (`t^2 < 4e`) with `w = y^2`, `y` a positive rational: then
  `y < 2`, `y ≠ 1`; with `g = gcd i j`, `D i = D j` exactly when the relative
  indices `i / g` and `j / g` both pass the arithmetic test `T y g k`, which can
  hold only for `k ∈ {1, 2, 3, 5}`. Fibers have at most two members, except the
  fiber `{1, 2, 3, 5}` of `{3, 5}` at `y = 1/2`.
* Powered prime steps on every circular pair: with the reduced invariant at `h`
  equal to `A_h / B_h`, `B_h ≥ 2`, and a prime `p = 2m + 1 ≥ 5`,
  `D (2hp) = D (2h)` exactly when `p = 5`, `h = 1` and `w ∈ {3/2, 5/2}`; for
  `q ≥ 3` coprime to `p`, `B_h^m ≥ q p` forces `D (q h p) ≠ D (q h)`, which
  always holds when `2 ≤ q ≤ 13` and `p ≥ 17`, or `q = 3` and `p ≥ 11`.
-/

@[expose] public section

namespace LSE

/-- Primes dividing the absolute reduced numerator of a rational number. -/
def primeSupport (x : ℚ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∣ x.num.natAbs


/-- The trace recurrence for a quotient and its inverse. -/
def tracePolynomial {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n + 2 => x * tracePolynomial x (n + 1) - tracePolynomial x n

/-- The quotient of the two conjugates, written using their common norm. -/
def rootQuotient {R : Type*} [CommRing R] [Algebra ℚ R] (e : ℚ) (a : R) : R :=
  a ^ 2 * algebraMap ℚ R e⁻¹

/-- The normalized power discriminant at index j. -/
def orbitDiscriminant (t e : ℚ) (j : ℕ) : ℚ :=
  (2 - tracePolynomial (t ^ 2 / e - 2) j) / 4

/-- The prime support at index j. -/
def orbitSupport (t e : ℚ) (j : ℕ) : Set ℕ :=
  {p | primeSupport (orbitDiscriminant t e j) p}

/-- The rational squared trace divided by the norm at index h. -/
def powerInvariant (t e : ℚ) (h : ℕ) : ℚ :=
  tracePolynomial (t ^ 2 / e - 2) h + 2

/-- The unsigned numerator of the reduced rational shape. -/
def shapeNumerator (w : ℚ) : ℕ :=
  w.num.natAbs

/-- The reduced denominator, with the sign of the shape. -/
def shapeDenominator (w : ℚ) : ℤ :=
  if w < 0 then -(w.den : ℤ) else w.den

/-- The real or split first-index fiber. -/
def realFirstFiber (A : ℕ) (B : ℤ) : Set ℕ :=
  {i | i = 1 ∨ (i = 2 ∧ B < 0 ∧ (A = 1 ∨ A = 2 ∨ A = 4)) ∨
    (i = 3 ∧ (∃ k : ℕ, (A : ℤ) - B = 3 ^ k ∨ (A : ℤ) - B = 2 * 3 ^ k)) ∨
    (i = 5 ∧ A = 1 ∧ B = -1)}

namespace Circle

/-- The Möbius coordinate of an absolute trace. -/
def mobiusRatio (y : ℚ) : ℚ :=
  (2 - y) / (2 + y)

/-- The reduced numerator and denominator of the Möbius coordinate. -/
def mobiusPair (y : ℚ) : ℤ × ℤ :=
  ((mobiusRatio y).num, (mobiusRatio y).den)

end Circle

/-- The four allowed circular relative indices and their arithmetic tests. -/
def circularRelativeTest (y : ℚ) (g k : ℕ) : Prop :=
  let z := |tracePolynomial y g|
  let a := (Circle.mobiusPair z).1
  let b := (Circle.mobiusPair z).2
  k = 1 ∨ (k = 2 ∧ (b - a = 1 ∨ b - a = 2)) ∨
    (k = 3 ∧ 3 * a ≠ b ∧ ∃ l : ℕ, 0 < l ∧
      ((3 * b - a : ℤ) : ℚ) / ((|3 * a - b| : ℤ) : ℚ) = (3 : ℚ) ^ l) ∨
    (k = 5 ∧ (a, b) = (3, 5))

/-- Indices of the exceptional circle fiber with prime support {3, 5}. -/
def exceptionalIndices : Finset ℕ :=
  {1, 2, 3, 5}


/-- The absolute denominator of the real family of three-element fibers. -/
def tripleFiberFamilyDenominator (k : ℕ) : ℕ :=
  3 ^ (k + 2) - 1

end LSE

namespace LSE


/-- The real and circular fibers and the powered-step bound. -/
structure Classification (t e : ℚ) : Prop where
  square_class : (∃ y : ℚ, 0 < y ∧ t ^ 2 / e = y ^ 2) ↔ (∃ r : ℚ, 0 < r ∧ e = r ^ 2)
  real_family :
    Function.Injective (fun k : ℕ ↦ (1 : ℚ) / -(tripleFiberFamilyDenominator k : ℚ)) ∧
    ∀ k j : ℕ, 0 < j →
      (orbitSupport 1 (-(tripleFiberFamilyDenominator k : ℚ)) 1 =
        orbitSupport 1 (-(tripleFiberFamilyDenominator k : ℚ)) j ↔
          j ∈ ({1, 2, 3} : Set ℕ))
  real_pairs : 4 * e < t ^ 2 → ∀ {i j : ℕ}, 0 < i → 0 < j →
    let w := t ^ 2 / e
    let F := realFirstFiber (shapeNumerator w) (shapeDenominator w)
    (orbitSupport t e i = orbitSupport t e j ↔ i = j ∨ i ∈ F ∧ j ∈ F)
  circle_parameter : t ^ 2 < 4 * e → ∀ {y : ℚ}, 0 < y → t ^ 2 / e = y ^ 2 →
    y < 2 ∧ y ≠ 1
  circle_relative : t ^ 2 < 4 * e → ∀ {y : ℚ}, 0 < y → t ^ 2 / e = y ^ 2 →
    ∀ {g k : ℕ}, 0 < g → 0 < k →
    (orbitSupport t e (g * k) = orbitSupport t e g ↔ circularRelativeTest y g k)
  circle_pairs : t ^ 2 < 4 * e → ∀ {y : ℚ}, 0 < y → t ^ 2 / e = y ^ 2 →
    ∀ {i j : ℕ}, 0 < i → 0 < j →
    let d := i.gcd j
    (orbitSupport t e i = orbitSupport t e j ↔
      circularRelativeTest y d (i / d) ∧ circularRelativeTest y d (j / d))
  circle_multiplicity : t ^ 2 < 4 * e → ∀ {y : ℚ}, 0 < y → t ^ 2 / e = y ^ 2 →
    ∀ S : Set ℕ,
    let F := {j : ℕ | 0 < j ∧ orbitSupport t e j = S}
    F.encard ≤ 2 ∨ (F = (↑exceptionalIndices : Set ℕ) ∧ y = 1 / 2 ∧ S = ({3, 5} : Set ℕ))
  circle_exception : t ^ 2 / e = (1 / 2 : ℚ) ^ 2 → ∀ {j : ℕ}, 0 < j →
    (orbitSupport t e j = ({3, 5} : Set ℕ) ↔ j ∈ exceptionalIndices)
  circle_primitive : t ^ 2 < 4 * e → ∀ {h : ℕ}, 0 < h →
    let w := powerInvariant t e h
    tracePolynomial (t ^ 2 / e - 2) h = (shapeNumerator w : ℚ) / w.den - 2 ∧
      0 < shapeNumerator w ∧ shapeNumerator w < 4 * w.den ∧
      2 ≤ w.den ∧ (shapeNumerator w).Coprime w.den
  even_prime : t ^ 2 < 4 * e → ∀ {h p : ℕ}, 0 < h → p.Prime → 5 ≤ p →
    (orbitSupport t e ((2 * h) * p) = orbitSupport t e (2 * h) ↔
      p = 5 ∧ h = 1 ∧ (t ^ 2 / e = 3 / 2 ∨ t ^ 2 / e = 5 / 2))
  coprime_prime : t ^ 2 < 4 * e → ∀ {q h m : ℕ}, 0 < h → 3 ≤ q →
    (2 * m + 1).Prime → 5 ≤ 2 * m + 1 → q.Coprime (2 * m + 1) →
    q * (2 * m + 1) ≤ (powerInvariant t e h).den ^ m →
    orbitSupport t e ((q * h) * (2 * m + 1)) ≠ orbitSupport t e (q * h)
  small_source : t ^ 2 < 4 * e → ∀ {q h m : ℕ}, 0 < h → 2 ≤ q → q ≤ 13 →
    (2 * m + 1).Prime → 17 ≤ 2 * m + 1 →
    orbitSupport t e ((q * h) * (2 * m + 1)) ≠ orbitSupport t e (q * h)
  cube_source : t ^ 2 < 4 * e → ∀ {h m : ℕ}, 0 < h → (2 * m + 1).Prime → 11 ≤ 2 * m + 1 →
    orbitSupport t e ((3 * h) * (2 * m + 1)) ≠ orbitSupport t e (3 * h)

/-- The physical discriminants, powered trace invariants, and classification. -/
theorem repeated_prime_supports {R : Type*} [CommRing R] [IsReduced R] [Algebra ℚ R]
    (t e : ℚ) (a b : R) (ht : a + b = algebraMap ℚ R t) (hn : a * b = algebraMap ℚ R e)
    (he : e ≠ 0) (hquotient : ∀ j : ℕ, 0 < j → rootQuotient e a ^ j ≠ 1) :
    (∀ j : ℕ, algebraMap ℚ R (orbitDiscriminant t e j) =
      1 - (a ^ j + b ^ j) ^ 2 * algebraMap ℚ R ((4 * e ^ j)⁻¹)) ∧
    (∀ h : ℕ, algebraMap ℚ R (powerInvariant t e h) =
      (a ^ h + b ^ h) ^ 2 * algebraMap ℚ R ((e ^ h)⁻¹)) ∧ Classification t e := by
  sorry

end LSE
