# A sixfold Kummer estimate for the signed Nagell–Ljunggren equation

[Repository PDF](paper/signed-nagell-ljunggren.pdf) · [LaTeX source](paper/main.tex) · [Lean endpoints](lean/SignedNL/Main.lean) · [Proof map](VERIFICATION.md) · [Axiom audit](lean/Audit.lean)

The preprint studies $1+x+\cdots+x^{n-1}=y^q$ for integers $|x|,|y|>1$, $n>2$ and $q\ge 2$. Its classification **assumes Hypothesis 2.1**. It also uses [Bennett and Levin, Proposition 1](https://arxiv.org/pdf/1312.4037#page=2) for the signed reduction. Lean now checks the conditional derivation of **both Theorem 1.1 and Theorem 1.2**. The manuscript’s verification paragraph records the earlier checks available at submission.

## What Lean checks

Write $f(x)=x^4+x^3+x^2+x+1$. All the following declarations belong to the `SignedNL` namespace. The first two are the precise checks named in the submitted manuscript. The remaining results extend the record after submission.

| Declaration | Scope |
| --- | --- |
| [no_fifth](lean/SignedNL/Fifth.lean) | Excludes $f(x)=y^5$ for $1<\lvert x\rvert<2^{140}$ and $y\in\mathbb N$, including the reduction to congruences. |
| [no_large_exp](lean/SignedNL/Large.lean) | Excludes $f(x)=y^q$ for integer $x$, $y\ge2$, $q\ge7$ and $y^q<2^{84}$. |
| [no_cube](lean/SignedNL/Cube.lean) | Excludes $f(x)=y^3$ for $\lvert x\rvert\ge10^4$ and $y\in\mathbb N$, for both signs of $x$. |
| [high_exp](lean/SignedNL/Quartic.lean) | Converts $1<\lvert x\rvert<2^{21}$ into the size condition for the large-exponent test. |
| [length_five](lean/SignedNL/Reduction.lean) | Combines all odd exponents at length five given the two discrete bounds on $\lvert x\rvert$. |
| [known_solves](lean/SignedNL/Statement.lean) | Checks every listed identity, including both signs of the square roots. |
| [classification_of_size](lean/SignedNL/Reduction.lean) | Proves the signed classification assuming `BennettLevin` and `SizeBounds`. |
| [gamma_pi](lean/SignedNL/Gamma.lean) | Proves $\gamma+\log(2\pi)\ge 2.41509272$ from a harmonic approximation and rational logarithm bounds. |
| [Profile.cost_le](lean/SignedNL/FeeTable.lean) | Bounds all three cost terms for both profiles using the reciprocal intervals and the explicit logarithm certificates. |
| [Row.table](lean/SignedNL/Table.lean) | Checks all five paired rates by integrating the piecewise linear tests. |
| [local_estimate](lean/SignedNL/Local.lean) | Bounds the contribution at each prime using the local tests, with no coprimality assumption on $N,D$. |
| [height_of_comparison](lean/SignedNL/Comparison.lean) | Proves Theorem 1.2, including the bounds $92.206$ and $13.872$, from the six-root comparison. |
| [classification_of_comparison](lean/SignedNL/Comparison.lean) | Proves the classification from the comparison and Bennett–Levin. |
| [mark_bounds](lean/SignedNL/Arch.lean) | Verifies nonrationality and the archimedean height at every embedding. |
| [master](lean/SignedNL/Fibre.lean) | Checks the comparison averaged over all six roots, including reducible fibres. |
| [Jets.realize](lean/SignedNL/Realize.lean) | Constructs the local choices for all ten cases from the first-order rules. |
| [constant_of_hypothesis](lean/SignedNL/Spectral.lean) | Combines the unrestricted inequality with separated layer bounds, the flag charge, scalar contacts and the finite part of the height. |
| [theorem_1_2](lean/SignedNL/Main.lean) | Derives the full multiplicity and logarithmic bounds from `Hypothesis21`. |
| [signed_nagell_ljunggren](lean/SignedNL/Main.lean) | Proves the explicit equivalence with the four listed families from `Hypothesis21` and `BennettLevin`. |

**External inputs.** [Hypothesis21](lean/SignedNL/Spectral.lean) states the constant-mark specialization of the cited spectral and local results used here. [BennettLevin](lean/SignedNL/Statement.lean) states the three restrictions used from the signed classical reduction. The six-root comparison and the size bounds are derived inside Lean. [The proof map](VERIFICATION.md) explains the specialization and how it relates to the paper. The two external inputs are assumed. Their derivation from literature or from upstream Lean theorems remains outside this project.

[The public OpenAI proof of Beal’s conjecture](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) has a different scope. In particular, the [Lean spectral interface](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Spectral.lean) uses a stability condition and one band. The paper invokes unrestricted weights and a profile with orders one and two. Both hypotheses of the current classification theorem are printed by the audit.

## Reproduce the checks

Use Lean 4.34.1 through elan. The Lake manifest pins Mathlib and its dependencies. Run these commands from this directory.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false Audit.lean
```

For an automated check of the audit output and a kernel replay of the project, run the following in `lean/` after building. Python 3.11 or later suffices.

```sh
lake env python3 verify.py --replay
```

The audit prints the types and transitive axioms of the public results. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Check the hypotheses as well as the axioms. The finite certificates use kernel evaluation. The proofs use Mathlib’s principal ideal theorem for the fifth cyclotomic field and an explicit descent for real units.

Run the independent arithmetic checks from the topic directory with Python 3.11 or later. They use only the standard library.

```sh
python3 certificates/profiles.py
python3 certificates/sieves.py
```

The first script bounds logarithms by rational intervals and checks the profile calculations. Its input bound on $\gamma+\log(2\pi)$ also has a separate Lean proof. The second checks the successive sieve counts, the unit calculation modulo five and both prime products. Neither script is an input to Lean.

## Repository edition

The repository edition uses the contributor name **wingsyuyi-satori** and links to these proofs. Its mathematical text is identical to the submission of 16 December 2026. Run pdfLaTeX twice on [main.tex](paper/main.tex) to reproduce the paper.

The manuscript records the role of OpenAI Codex and makes no claim of human authorship. It is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying code uses the repository’s [Apache-2.0 license](../LICENSE).
