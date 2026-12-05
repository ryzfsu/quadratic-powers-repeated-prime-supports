# Repeated prime supports along powers of quadratic numbers

Ruiyi Zhang

DOI: [10.5281/zenodo.24872784](https://doi.org/10.5281/zenodo.24872784)

Lean (Palomar): [PALOMAR-2026-12-05-000093](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000093), verified at commit
[`4c8a14d2e79eb2ac16c74eb9da5c77007b52c767`](https://github.com/ryzfsu/quadratic-powers-repeated-prime-supports/tree/4c8a14d2e79eb2ac16c74eb9da5c77007b52c767) of the `palomar` branch
(its Lean files are identical to [`lean/`](lean/) on `main`)

Lean formalization of Theorem 1.1. [Paper](main.pdf) · [LaTeX source](source/) · [Lean package](lean/)

## Main theorem

Let $`\alpha,\beta`$ be two roots with rational sum $`t`$ and rational product $`e\ne0`$
(conjugates in a quadratic field, or a split pair in $`\mathbb{Q}\times\mathbb{Q}`$), and suppose
$`\alpha^2/e`$ has infinite order. Put $`V_n=\alpha^n+\beta^n`$,
$`w_n=V_n^2/e^n`$ and $`\delta_n=1-w_n/4`$. Let $`D_n`$ be the set of primes dividing the
numerator of $`\delta_n`$ in lowest terms. Write $`w=w_1=t^2/e=A/B`$ in lowest terms with $`A>0`$,
put $`x=w-2`$, and let $`C_0=2`$, $`C_1=X`$, $`C_{n+2}=XC_{n+1}-C_n`$.

**Theorem 1.1.**

1. **Real pairs** ($`t^2>4e`$). For $`i,j\ge1`$, $`D_i=D_j`$ exactly when $`i=j`$ or both
   indices lie in $`F(A,B)\subseteq\{1,2,3,5\}`$, where $`1\in F(A,B)`$ always;
   $`2\in F(A,B)`$ iff $`B<0`$ and $`A\in\{1,2,4\}`$; $`3\in F(A,B)`$ iff $`A-B=3^l`$ or $`2\cdot3^l`$
   with $`l\ge0`$; $`5\in F(A,B)`$ iff $`(A,B)=(1,-1)`$. For every $`k\ge0`$, the pairs with $`t=1`$,
   $`e=1-3^{k+2}`$ have pairwise distinct $`w`$, and their first fiber is $`\{1,2,3\}`$.
2. **Circular pairs with a square invariant** ($`t^2<4e`$). The invariant $`w`$ is a positive
   rational square exactly when $`e`$ is. If $`w=y^2`$ with $`y\in\mathbb{Q}_{>0}`$, then $`y<2`$ and
   $`y\ne1`$. For $`g\ge1`$ put $`s_g=|C_g(y)|/2`$ and write $`(1-s_g)/(1+s_g)=c/d`$ in lowest terms
   with $`d>0`$. The test $`T(y,g,k)`$ holds exactly when $`k=1`$; or $`k=2`$ and $`d-c\in\{1,2\}`$; or
   $`k=3`$, $`3c\ne d`$ and $`(3d-c)/|3c-d|=3^l`$ with $`l\ge1`$; or $`k=5`$ and $`(c,d)=(3,5)`$.
   For positive $`g,k`$, $`D_{gk}=D_g`$ exactly when $`T(y,g,k)`$ holds. For $`i,j\ge1`$ and
   $`g=\gcd(i,j)`$, $`D_i=D_j`$ exactly when $`T(y,g,i/g)`$ and $`T(y,g,j/g)`$ both hold. Each fiber
   has at most two members, except for $`S=\{3,5\}`$ at $`y=1/2`$, whose fiber is $`\{1,2,3,5\}`$.
3. **Powered prime steps for all circular pairs** ($`t^2<4e`$). For $`h\ge1`$ write
   $`C_h(x)=A_h/B_h-2`$ with $`0<A_h<4B_h`$, $`B_h\ge2`$ and $`\gcd(A_h,B_h)=1`$. For every prime
   $`p=2m+1\ge5`$,
   $`D_{2hp}=D_{2h}`$ if and only if $`p=5`$, $`h=1`$ and $`w\in\{3/2,5/2\}`$.
   For every $`q\ge3`$ coprime to $`p`$, $`B_h^m\ge qp`$ implies $`D_{qhp}\ne D_{qh}`$. One always has
   $`D_{qhp}\ne D_{qh}`$ if $`2\le q\le13`$ and $`p\ge17`$, or if $`q=3`$ and $`p\ge11`$.

For example, the Fibonacci and Pell recurrences, $`(t,e)=(1,-1)`$ and $`(2,-1)`$, have first
fibers $`\{1,2,3,5\}`$ and $`\{1,2\}`$.

The Palomar registry entry [PALOMAR-2026-12-05-000093](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000093) registers commit 4c8a14d2e79eb2ac16c74eb9da5c77007b52c767 of the
`palomar` branch, whose Lean files are identical to `lean/` here. The Lean statement of Theorem 1.1 is `LSE.repeated_prime_supports`; its definitions and the
statement checked by Palomar's comparator are in [lean/Challenge.lean](lean/Challenge.lean).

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

Ruiyi Zhang, *Repeated prime supports along powers of quadratic numbers*, preprint, Zenodo, 2026. https://doi.org/10.5281/zenodo.24872784
[CITATION.cff](CITATION.cff)

```bibtex
@misc{zhang2026repeatedprimesupports,
  author = {Zhang, Ruiyi},
  title  = {Repeated prime supports along powers of quadratic numbers},
  year      = {2026},
  publisher = {Zenodo},
  note      = {Preprint},
  doi       = {10.5281/zenodo.24872784},
  url       = {https://doi.org/10.5281/zenodo.24872784}
}
```
