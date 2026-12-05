# Repeated prime supports along powers of quadratic numbers

Ruiyi Zhang

Lean formalization of Theorem 1.1. [Paper](main.pdf) · [LaTeX source](source/) · [Lean package](lean/)

## Lean formalization

For two roots with rational sum, nonzero rational product and quotient of
infinite order, the prime support of a power consists of the prime divisors
of the reduced numerator of its normalized discriminant. Theorem 1.1
classifies equal supports at all positive indices for real roots, split
pairs and nonreal roots with positive square norm. It also gives an exact
even-source prime-step criterion and a denominator bound excluding
coprime powered prime steps for nonreal roots of arbitrary norm.
[LSE.repeated_prime_supports](lean/LSE.lean)

| Part of the paper | Lean declaration |
| --- | --- |
| Theorem 1.1 | `LSE.repeated_prime_supports` |
| Power discriminant and trace invariant | `LSE.traceDiscriminant_of_pair`, `LSE.powerInvariant_pair` |
| Support gcd and passage to the coordinates at a multiple | `LSE.traceSupport_gcd`, `LSE.traceSupport_mul` |
| Real or split classification and infinite family | `LSE.Classification.real_pairs`, `LSE.Classification.real_family` |
| Circular square criterion and range | `LSE.Classification.square_class`, `LSE.Classification.circle_parameter` |
| Circular multiplier tests and equal supports | `LSE.Classification.circle_relative`, `LSE.Classification.circle_pairs` |
| Circular multiplicity and exception | `LSE.Classification.circle_multiplicity`, `LSE.Classification.circle_exception` |
| Powered coordinates and prime steps | `LSE.Classification.circle_primitive`, `LSE.Classification.even_prime`, `LSE.Classification.coprime_prime`, `LSE.Classification.small_source`, `LSE.Classification.cube_source` |

Import `LSE` to use the theorem. The pinned toolchain is Lean 4.35.0-rc4,
and the manifest pins Mathlib and its dependencies. The axiom report is

```text
'LSE.repeated_prime_supports' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The paper build, Lean build, and comparator replay commands are in the build
guide. [Build guide](BUILD.md) · [License](LICENSE.md)

## Citation

Ruiyi Zhang, *Repeated prime supports along powers of quadratic numbers*, preprint, 2026.
[CITATION.cff](CITATION.cff)

```bibtex
@misc{zhang2026repeatedprimesupports,
  author = {Zhang, Ruiyi},
  title  = {Repeated prime supports along powers of quadratic numbers},
  year   = {2026},
  note   = {Preprint}
}
```
