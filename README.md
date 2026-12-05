# Repeated prime supports along powers of quadratic numbers

Ruiyi Zhang

This Lean package proves Theorem 1.1 as `LSE.repeated_prime_supports`.
A quadratic power has a prime support consisting of the prime divisors of the
reduced numerator of its normalized discriminant. The theorem classifies
equal supports at positive indices in the real, split, and square-invariant
circular cases. It also gives the even-source prime-step classification and
an explicit exclusion bound for coprime powered prime steps on circular
inputs.

## Main theorem

Let $\alpha,\beta$ be two roots with rational sum $t$ and rational product $e\ne0$
(conjugates in a quadratic field, or a split pair in $\mathbb Q\times\mathbb Q$), and suppose
$\alpha^2/e$ has infinite order. Put $V_n=\alpha^n+\beta^n$,
$w_n=V_n^2/e^n$ and $\delta_n=1-w_n/4$. Let $D_n$ be the set of primes dividing the
numerator of $\delta_n$ in lowest terms. Write $w=w_1=t^2/e=A/B$ in lowest terms with $A>0$,
put $x=w-2$, and let $C_0=2$, $C_1=X$, $C_{n+2}=XC_{n+1}-C_n$.

**Theorem 1.1.**

1. **Real pairs** ($t^2>4e$). For $i,j\ge1$, $D_i=D_j$ exactly when $i=j$ or both
   indices lie in $F(A,B)\subseteq\{1,2,3,5\}$, where $1\in F(A,B)$ always;
   $2\in F(A,B)$ iff $B<0$ and $A\in\{1,2,4\}$; $3\in F(A,B)$ iff $A-B=3^l$ or $2\cdot3^l$
   with $l\ge0$; $5\in F(A,B)$ iff $(A,B)=(1,-1)$. For every $k\ge0$, the pairs with $t=1$,
   $e=1-3^{k+2}$ have pairwise distinct $w$, and their first fiber is $\{1,2,3\}$.
2. **Circular pairs with a square invariant** ($t^2<4e$). The invariant $w$ is a positive
   rational square exactly when $e$ is. If $w=y^2$ with $y\in\mathbb Q_{>0}$, then $y<2$ and
   $y\ne1$. For $g\ge1$ put $s_g=|C_g(y)|/2$ and write $(1-s_g)/(1+s_g)=c/d$ in lowest terms
   with $d>0$. The test $T(y,g,k)$ holds exactly when $k=1$; or $k=2$ and $d-c\in\{1,2\}$; or
   $k=3$, $3c\ne d$ and $(3d-c)/|3c-d|=3^l$ with $l\ge1$; or $k=5$ and $(c,d)=(3,5)$.
   For positive $g,k$, $D_{gk}=D_g$ exactly when $T(y,g,k)$ holds. For $i,j\ge1$ and
   $g=\gcd(i,j)$, $D_i=D_j$ exactly when $T(y,g,i/g)$ and $T(y,g,j/g)$ both hold. Each fiber
   has at most two members, except for $S=\{3,5\}$ at $y=1/2$, whose fiber is $\{1,2,3,5\}$.
3. **Powered prime steps for all circular pairs** ($t^2<4e$). For $h\ge1$ write
   $C_h(x)=A_h/B_h-2$ with $0<A_h<4B_h$, $B_h\ge2$ and $\gcd(A_h,B_h)=1$. For every prime
   $p=2m+1\ge5$,
   $D_{2hp}=D_{2h}$ if and only if $p=5$, $h=1$ and $w\in\{3/2,5/2\}$.
   For every $q\ge3$ coprime to $p$, $B_h^m\ge qp$ implies $D_{qhp}\ne D_{qh}$. One always has
   $D_{qhp}\ne D_{qh}$ if $2\le q\le13$ and $p\ge17$, or if $q=3$ and $p\ge11$.

For example, the Fibonacci and Pell recurrences, $(t,e)=(1,-1)$ and $(2,-1)$, have first
fibers $\{1,2,3,5\}$ and $\{1,2\}$.

The Lean statement of Theorem 1.1 is `LSE.repeated_prime_supports`; its definitions and the
statement checked by Palomar's comparator are in [Challenge.lean](Challenge.lean).

## Lean declarations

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
