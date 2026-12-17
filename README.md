# Mathematical research

[![Lean verification](https://github.com/wingsyuyi-satori/math-research/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/wingsyuyi-satori/math-research/actions/workflows/verify.yml)

[Collected edition v1.0.0](https://github.com/wingsyuyi-satori/math-research/releases/tag/v1.0.0) · [Reproduction](two-parabolic-groups/VERIFICATION.md) · [Proof index](two-parabolic-groups/verification/THEOREMS.md) · [中文导读](two-parabolic-groups/README_zh.md)

**wingsyuyi-satori** · OpenAI Codex assisted substantially with mathematical derivation, formalization, testing and writing. These are research preprints. Scope and correspondence to the literature remain open to review.

## [The shuffle equation on primitive Pythagorean triples](miyazaki-shuffle/)

[Lean classification](miyazaki-shuffle/lean/Result.lean) with the Beal theorem and an explicit spectral hypothesis, `SingleSlot`.

## [Bounded continued fractions for powers of seven](zaremba-seven/)

[Multiplicity bounds](zaremba-seven/lean/Seven/Counts.lean), a prescribed-lift obstruction and independently checkable witnesses.

## [A sixfold Kummer estimate for the signed Nagell–Ljunggren equation](signed-nagell-ljunggren/)

[Repository manuscript](signed-nagell-ljunggren/paper/signed-nagell-ljunggren.pdf) · [Source](signed-nagell-ljunggren/paper/main.tex) · [Proof scope and reproduction](signed-nagell-ljunggren/README.md) · [Lean audit](signed-nagell-ljunggren/lean/Audit.lean)

The preprint gives a conditional classification for both signs of the base. Lean checks the multiplicity theorem under the spectral and local input, and the classification with the additional signed reduction of Bennett and Levin. The [proof map](signed-nagell-ljunggren/VERIFICATION.md) details the two explicit hypotheses and the verified steps.

## [Uniform relations for square-zero pairs and length bounds for two parabolics](uniform-relations/)

[![Paper II verification](https://github.com/wingsyuyi-satori/math-research/actions/workflows/paper-ii.yml/badge.svg?branch=main)](https://github.com/wingsyuyi-satori/math-research/actions/workflows/paper-ii.yml)

[Revised Paper II](uniform-relations/paper/02-uniform-relations.pdf) · [Source](uniform-relations/paper/main.tex) · [Root test](uniform-relations/lean/PaperII.lean#L18-L36) · [Theorem index](uniform-relations/THEOREMS.md) · [241-entry audit](uniform-relations/lean/CheckVolumeTwo.lean#L179-L198) · [Reproduction](uniform-relations/README.md)

The root criterion decides when one word works for all square-zero pairs under a polynomial constraint. The revised article also gives finite and asymptotic bounds on relation lengths for individual rational parameters. Its Lean index covers 22 numbered results and two remarks. The original three comparison statements remain available in the collected project.

~~~sh
cd uniform-relations/lean
lake exe cache get && lake build && lake env python3 verify.py
~~~

## [Arithmeticity of rational two-parabolic groups](rational-arithmeticity/)

[![Paper IV verification](https://github.com/wingsyuyi-satori/math-research/actions/workflows/paper-iv.yml/badge.svg?branch=main)](https://github.com/wingsyuyi-satori/math-research/actions/workflows/paper-iv.yml)

[Revised Paper IV](rational-arithmeticity/paper/04-arithmeticity.pdf) · [Source](rational-arithmeticity/paper/main.tex) · [Statements](rational-arithmeticity/lean/Challenge.lean#L39-L148) · [Proofs](rational-arithmeticity/lean/Solution.lean#L16-L28) · [Section guide](rational-arithmeticity/lean/PROOF.md) · [Verification](rational-arithmeticity/lean/audit/README.md)

For reduced $q=s/t$ with $t>0$ and $0<|q|<4$, the two shear generators give precisely the subgroup of $\mathrm{SL}_2(\mathbb Z[1/t])$ fixing the first basis vector modulo $s$. Its index is $s^2\prod_{p\mid |s|}(1-p^{-2})$. The proof constructs the fractional translation required in the earlier reduction when $t>1$. The second theorem classifies dense rational subgroups containing a nonidentity unipotent, allowing infinitely many denominator primes.

~~~sh
cd rational-arithmeticity/lean
lake exe cache get && python3 verify.py
~~~

## [Two-parabolic groups · collected edition](two-parabolic-groups/)

[Trace criterion, lines 42–48](https://github.com/wingsyuyi-satori/math-research/blob/v1.0.0/two-parabolic-groups/Statement.lean#L42-L48) · [Polynomial law, lines 81–90](two-parabolic-groups/Statement.lean#L81-L90) · [Global reduction, lines 252–260](two-parabolic-groups/Statement.lean#L252-L260)

For rational determinant-one matrices $X,Y$ with $\mathrm{tr}(Y)=2$, put $T=\mathrm{tr}(X)$ and $d=\mathrm{tr}(XY)-T$. The marked pair freely generates exactly when

$$
d \ne 0 \quad\text{and}\quad \lvert T+nd\rvert \ge 2 \quad \text{for every } n \in \mathbb{Z}.
$$

For the two standard shears this recovers the rational Lyndon–Ullman criterion. The four articles develop the group-theoretic, ring-theoretic, geometric and arithmetic consequences.

| Paper | Main question | Lean comparison |
| --- | --- | --- |
| [I. Freeness](two-parabolic-groups/output/pdf/01-freeness.pdf) | How does a trace progression detect freeness? | [8 declarations](two-parabolic-groups/Palomar/Freeness/) |
| [II. Uniform relations (collected edition)](two-parabolic-groups/output/pdf/02-uniform-relations.pdf) | When does one word work over every ring under the same polynomial constraint? | [3 declarations](two-parabolic-groups/Palomar/Laws/) |
| [III. Short relations](two-parabolic-groups/output/pdf/03-short-relations.pdf) | Which lengths and subwords are forced by the parameter? | [4 declarations](two-parabolic-groups/Palomar/Relators/) |
| [IV. Arithmeticity (collected edition)](two-parabolic-groups/output/pdf/04-arithmeticity.pdf) | Which matrix memberships imply a full family of elementary translations? | [11 declarations](two-parabolic-groups/Palomar/Arithmeticity/) |

The [132-page collected edition](two-parabolic-groups/output/pdf/lu-extensions.pdf) and [standalone papers](two-parabolic-groups/PAPERS.md) share source sections. Paper III contains an additional written argument on the Riley boundary. Formal coverage is specified declaration by declaration. The revised [Paper IV](rational-arithmeticity/) supplies the general fractional translation for nonintegral rational parameters in the open interval. The earlier PDFs and examples remain available here.

### Reproduce the collected edition from a clean checkout

With Git, Elan and Python 3.10 or newer, use Lean **4.35.0** and mathlib **v4.35.0**, pinned inside the topic.

```sh
cd two-parabolic-groups
lake exe cache get && lake build
lake env python3 verify.py --kernels
lake env python3 scripts/check_statements.py
python3 scripts/check_examples.py
```

[Verification notes](two-parabolic-groups/VERIFICATION.md) cover the 220-declaration axiom audit, replay of the same export by six checkers and separate [Palomar preflight](two-parabolic-groups/Palomar/README.md). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The four isolated Challenge files contain the 26 question placeholders used for comparison. The proof modules have no such placeholders.

Each topic owns its build files, manuscripts, scripts and research data. The [archive manifest](SHA256SUMS) covers this checkout. The [signed Nagell–Ljunggren manuscript](signed-nagell-ljunggren/paper/) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Other original material is available under [Apache-2.0](LICENSE). See the [arithmeticity provenance](rational-arithmeticity/lean/provenance/README.md) for the adapted Lean sources. Fetched dependencies retain their own licenses.

### Maintaining the manifest

For a new revision, stage the intended files and run `python3 scripts/release_manifest.py` from the repository root, then stage `SHA256SUMS`. The script hashes the staged Git blobs and excludes the manifest itself. A release ZIP uses the prefix `math-research/`.
