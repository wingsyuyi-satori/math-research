# Uniform relations for square-zero pairs and length bounds for two parabolics

**wingsyuyi-satori** · Revised Paper II of *Relations in two-parabolic groups*

[![Paper II verification](https://github.com/wingsyuyi-satori/math-research/actions/workflows/paper-ii.yml/badge.svg?branch=main)](https://github.com/wingsyuyi-satori/math-research/actions/workflows/paper-ii.yml)

[PDF](paper/02-uniform-relations.pdf) · [TeX](paper/main.tex) · [Theorem index](THEOREMS.md) · [Root test](lean/PaperII.lean#L18-L36) · [Audit](lean/CheckVolumeTwo.lean#L179-L198) · [Types and axioms](verification/local-audit.txt)

For a fixed nonzero integral polynomial $P$ and $m\geq 1$, when does a single nonempty freely reduced word in $1+x,1+y$ work for every square-zero pair in every unital associative ring satisfying $P(xy+yx)^m=0$? The test asks for a relation at each complex root of $P$ on the elementary shears with lower parameter equal to that root and upper parameter one. The relation at a root may depend on the root.

For $P\ne\pm1$ passing this test, the shortest universal law has length $\Theta_P(m)$. A second problem fixes a rational parameter $s/t$ in lowest terms with $0<|s|<4t$. Section 4 gives finite and uniform asymptotic estimates for relation length and syllable count in terms of the prime powers in $t$.

## What to inspect

* [Definitions](lean/Statement.lean#L65-L102) place the word before the ring and the pair. [The three original proofs](lean/Palomar/Laws/Solution.lean) implement the split criterion, the order-one polynomial test and the linear bounds.
* [Positive orders](lean/PaperII.lean#L18-L36) use the root test for the polynomial power. [Attained minimum](lean/PaperII.lean#L148-L164) and [constant case](lean/PaperII.lean#L192) treat the shortest word explicitly.
* [Theorem index](THEOREMS.md) connects 22 numbered results and two remarks to the corresponding declarations. Lemma 4.3 uses the same half-walk argument in both presentations. Several entries require more than one Lean result.
* [Original comparison package](../two-parabolic-groups/Palomar/Laws/) retains its three targets. The expanded audit has **241** entries, including intermediate lemmas. It does not imply that a registry has compared all these statements or that the prose has received peer review.

## Reproduce from a clean checkout

Use Git, Elan and Python 3.10 or newer. The project pins Lean **4.35.0** (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib **v4.35.0** (`56a005855ea17e0b0958f73ec801ae140b0a1679`).

~~~sh
cd uniform-relations/lean
python3 -B ../verification/check.py
lake exe cache get && lake build && lake env python3 verify.py
~~~

The first command after changing directory checks the manuscript links, target lists, local records and dependency pins. The build compiles the proof library. The audit scans 180 Lean files, asks Lean to print the types and axiom dependencies, and checks the exact list of names. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The separate challenge file used in the original comparison is outside this build.

For proof replay, run the following from the same directory after building.

~~~sh
lake env python3 -u replay.py
~~~

[The workflow](../.github/workflows/paper-ii.yml) splits the export and replay across jobs. Each job verifies the digest and checks that the stream contains the requested theorem records and only the permitted axioms. The six runs are `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-ron` and `con-leche`. The first two are modes of the Lean checker. The local runner calls the binaries directly. Use a trusted checkout and toolchain.

[Local audit](verification/local-audit.txt) and [local replay record](verification/local-replay.json) document one run on the included proof sources. The export contained 54,321 declarations, including dependencies. CI creates a new export and compares all jobs to its own build digest. These tests check formal proofs. The mathematical correspondence of the definitions and the intended statements still needs human review.

## Source and provenance

Run `pdflatex -no-shell-escape -halt-on-error main.tex` in `paper/` until the references stabilize. The manuscript is self-contained. The [collected version](../two-parabolic-groups/output/pdf/02-uniform-relations.pdf) is preserved. The shared library, `Statement.lean` and the original solution are copied unchanged from [the collected project](../two-parabolic-groups/). No checkout of another project is needed for the build.

OpenAI Codex provided substantial assistance with derivation, formalization, testing and writing. This is a research preprint. The repository [license](../LICENSE) applies to the original material. Fetched dependencies retain their own licenses.
