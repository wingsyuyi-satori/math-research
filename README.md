# Mathematical research

[![Lean verification](https://github.com/wingsyuyi-satori/math-research/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/wingsyuyi-satori/math-research/actions/workflows/verify.yml)

[Version 1.0.0](https://github.com/wingsyuyi-satori/math-research/releases/tag/v1.0.0) · [Reproduction](two-parabolic-groups/VERIFICATION.md) · [Proof index](two-parabolic-groups/verification/THEOREMS.md) · [中文导读](two-parabolic-groups/README_zh.md)

**wingsyuyi-satori** · OpenAI Codex assisted substantially with mathematical derivation, formalization, testing and writing. These are research preprints. Scope and correspondence to the literature remain open to review.

## [Two-parabolic groups](two-parabolic-groups/)

[Trace criterion, lines 42–48](https://github.com/wingsyuyi-satori/math-research/blob/v1.0.0/two-parabolic-groups/Statement.lean#L42-L48) · [Polynomial law, lines 81–90](two-parabolic-groups/Statement.lean#L81-L90) · [Global reduction, lines 252–260](two-parabolic-groups/Statement.lean#L252-L260)

For rational determinant-one matrices $X,Y$ with $\operatorname{tr}Y=2$, put $T=\operatorname{tr}X$ and $d=\operatorname{tr}(XY)-T$. The marked pair freely generates exactly when

$$
d \ne 0 \quad\text{and}\quad \lvert T+nd\rvert \ge 2 \quad \text{for every } n \in \mathbb{Z}.
$$

For the two standard shears this recovers the rational Lyndon–Ullman criterion. The four articles develop the group-theoretic, ring-theoretic, geometric and arithmetic consequences.

| Paper | Main question | Lean comparison |
| --- | --- | --- |
| [I. Freeness](two-parabolic-groups/output/pdf/01-freeness.pdf) | How does a trace progression detect freeness? | [8 declarations](two-parabolic-groups/Palomar/Freeness/) |
| [II. Uniform relations](two-parabolic-groups/output/pdf/02-uniform-relations.pdf) | When does one word work over every ring under the same polynomial constraint? | [3 declarations](two-parabolic-groups/Palomar/Laws/) |
| [III. Short relations](two-parabolic-groups/output/pdf/03-short-relations.pdf) | Which lengths and subwords are forced by the parameter? | [4 declarations](two-parabolic-groups/Palomar/Relators/) |
| [IV. Arithmeticity](two-parabolic-groups/output/pdf/04-arithmeticity.pdf) | Which matrix memberships imply a full family of elementary translations? | [11 declarations](two-parabolic-groups/Palomar/Arithmeticity/) |

The [132-page collected edition](two-parabolic-groups/output/pdf/lu-extensions.pdf) and [standalone papers](two-parabolic-groups/PAPERS.md) share source sections. Paper III contains an additional written argument on the Riley boundary. Formal coverage is specified declaration by declaration. The general existence of fractional translations for all nonintegral rational parameters in the open interval is still a research question.

## Reproduce from a clean checkout

With Git, Elan and Python 3.10 or newer, use Lean **4.35.0** and mathlib **v4.35.0**, pinned inside the topic.

```sh
cd two-parabolic-groups
lake exe cache get && lake build
lake env python3 verify.py --kernels
lake env python3 scripts/check_statements.py
python3 scripts/check_examples.py
```

[Verification notes](two-parabolic-groups/VERIFICATION.md) cover the 220-declaration axiom audit, replay of the same export by six checkers and separate [Palomar preflight](two-parabolic-groups/Palomar/README.md). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The four isolated Challenge files contain the 26 question placeholders used for comparison. The proof modules have no such placeholders.

Each topic owns its build files, manuscripts, scripts and research data. The [archive manifest](SHA256SUMS) covers this release. Original material throughout this repository is available under [Apache-2.0](LICENSE). External dependencies are fetched separately and retain their own licenses.

### Maintaining the manifest

For a new revision, stage the intended files and run `python3 scripts/release_manifest.py` from the repository root, then stage `SHA256SUMS`. The script hashes the staged Git blobs and excludes the manifest itself. A release ZIP uses the prefix `math-research/`.
