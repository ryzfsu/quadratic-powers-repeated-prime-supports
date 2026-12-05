# Repeated prime supports along powers of quadratic numbers

Ruiyi Zhang

This Lean package proves Theorem 1.1 as `LSE.repeated_prime_supports`.
A quadratic power has a prime support consisting of the prime divisors of the
reduced numerator of its normalized discriminant. The theorem classifies
equal supports at positive indices in the real, split, and square-invariant
circular cases. It also gives the even-source prime-step classification and
an explicit exclusion bound for coprime powered prime steps on circular
inputs.

| Part of Theorem 1.1 | Lean module or declaration |
| --- | --- |
| Physical discriminants and power invariants | `LSE.Arithmetic.RootPairs` |
| Real and split fibers | `LSE.Classification.real_pairs` |
| Infinite real family of three-member fibers | `LSE.Classification.real_family` |
| Square-invariant circular fibers | `LSE.Classification.circle_relative`, `LSE.Classification.circle_pairs`, `LSE.Classification.circle_multiplicity`, `LSE.Classification.circle_exception` |
| Powered prime steps | `LSE.Classification.even_prime`, `LSE.Classification.coprime_prime`, `LSE.Classification.small_source`, `LSE.Classification.cube_source` |
| Theorem 1.1 | `LSE.repeated_prime_supports` in [LSE.lean](LSE.lean) |

## Build and verify

Install [Elan](https://github.com/leanprover/elan) and Git. From the Lean
package root run

```sh
lake exe cache get
lake build
lake build Solution
lake env lean SolutionAxioms.lean
lake env leanchecker LSE
sha256sum --check SOURCE-SHA256SUMS
```

The toolchain is Lean 4.35.0-rc4. The manifest pins Mathlib and its
dependencies. The axiom report is

```text
'LSE.repeated_prime_supports' depends on axioms: [propext, Classical.choice, Quot.sound]
```

With Bubblewrap and jq installed on x86-64 Linux, verify the separately
compiled Mathlib-only Challenge and the strict Solution build from their
NDJSON exports.

```sh
bash verification/palomar.sh /tmp/lse-palomar-evidence
```

The script runs Lake's comparator with the default Lean kernel and NanoDa.
It also replays the Solution with NanoDa's hard-error axiom allowlist.
[Challenge.lean](Challenge.lean) contains the comparator's single intended
theorem placeholder.

## Licence

The Lean source is available under the Apache License, Version 2.0.
See [LICENSE](LICENSE).
