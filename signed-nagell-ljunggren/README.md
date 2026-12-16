# A sixfold Kummer estimate for the signed Nagell–Ljunggren equation

[Submitted PDF](paper/signed-nagell-ljunggren.pdf) · [LaTeX source](paper/main.tex) · [Original upload](paper/Signed-Nagell-Ljunggren-Ziheng-Wang.zip) · [Lean statements](lean/SignedNL/Statement.lean) · [Axiom audit](lean/Audit.lean)

The preprint studies $1+x+\cdots+x^{n-1}=y^q$ for integers $|x|,|y|>1$, $n>2$ and $q\ge 2$. Its classification **assumes Hypothesis 2.1**. It also uses [Bennett and Levin, Proposition 1](https://arxiv.org/pdf/1312.4037#page=2) for the signed reduction. The companion Lean project is a partial formalization.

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

**Boundary of the formalization.** [SizeBounds](lean/SignedNL/Statement.lean) contains three arithmetic consequences of Theorem 1.2. Its proof from Hypothesis 2.1 remains open in this snapshot. [The public OpenAI proof of Beal’s conjecture](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) has a different scope. In particular, the [Lean spectral interface](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Spectral.lean) uses a stability condition and one band. The paper invokes unrestricted weights and a profile with orders one and two. The classical reduction and the discrete bounds occur as explicit hypotheses in the printed types.

## Reproduce the checks

Use Lean 4.34.1 through elan. The Lake manifest pins Mathlib and its dependencies. Run these commands from this directory.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false Audit.lean
```

The audit prints the types and transitive axioms of the public results. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Check the hypotheses as well as the axioms. The finite certificates use kernel evaluation. The proofs use Mathlib’s principal ideal theorem for the fifth cyclotomic field and an explicit descent for real units.

Run the independent arithmetic checks from the topic directory with Python 3.11 or later. They use only the standard library.

```sh
python3 certificates/profiles.py
python3 certificates/sieves.py
```

The first script bounds logarithms by rational intervals and checks the profile calculations, using the cited lower bound on $\gamma+\log(2\pi)$. The second checks the successive sieve counts, the unit calculation modulo five and both prime products. Neither script is an input to Lean.

## Submission record

The upload of 16 December 2026 contains one file, `main.tex`. Its SHA-256 digest is `6a466d2272d60256377d55109c45d8bad92d06961da455eccc9ad2ced606c5cf`. The original ZIP has SHA-256 digest `f0dcb952133dd190bb290a8ee424af8e771c5c6af1266799c91670265a252788`. Two pdfLaTeX passes reproduce the manuscript from the source. The submitted text is preserved separately from later advances in the code.

Ziheng Wang is the submitting contributor. The manuscript records the role of OpenAI Codex and makes no claim of human authorship. The manuscript and upload are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying code uses the repository’s [Apache-2.0 license](../LICENSE).
