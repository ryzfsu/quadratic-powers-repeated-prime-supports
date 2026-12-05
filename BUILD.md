# Build and verify

From the release root, verify the files.

```sh
sha256sum --check SHA256SUMS
```

## Paper

The archived PDF was built with pdfTeX 1.40.25 (TeX Live 2023/Debian),
AMS-LaTeX, AMSFonts, Computer Modern, `booktabs` and `hyperref`.
The timestamp is midnight UTC on December 5, 2026. Run from the release root.

```sh
cd source
export SOURCE_DATE_EPOCH=1796428800 FORCE_SOURCE_DATE=1
pdflatex -recorder -interaction=nonstopmode -halt-on-error -file-line-error main.tex
pdflatex -recorder -interaction=nonstopmode -halt-on-error -file-line-error main.tex
cmp main.pdf ../main.pdf
```

The last command compares the rebuilt PDF with the archived copy. [PDF](main.pdf)

## Lean

Install Elan and Git. Start from the release root. `lean-toolchain` pins
Lean 4.35.0-rc4, and `lake-manifest.json` pins Mathlib and its dependencies.
The checksum command below checks the Lean sources.

```sh
cd lean
sha256sum --check --strict SOURCE-SHA256SUMS
lake exe cache get
lake build
lake build Solution
lake env lean SolutionAxioms.lean
lake env leanchecker LSE
```

The axiom report for `LSE.repeated_prime_supports` lists `propext`,
`Classical.choice` and `Quot.sound`.

## Comparator

After the Lean build, run the supplied replay on x86-64 Linux with
Bubblewrap and jq. Use a new output directory for each replay.

```sh
bash verification/palomar.sh /tmp/lse-palomar-evidence
```

The script compiles the Mathlib-only challenge separately and builds the
solution in strict mode. It compares the exported declarations with the
Lean kernel and NanoDa and checks the axiom allowlist. It prints
`LSE_PALOMAR_PASS` on success. [Lean package instructions](lean/README.md)
