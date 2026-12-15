# Papers, results and research data

**Revised Paper IV** · [Arithmeticity of rational two-parabolic groups](../rational-arithmeticity/paper/04-arithmeticity.pdf) · [Single-file source](../rational-arithmeticity/paper/main.tex) · [Four Lean formulations](../rational-arithmeticity/lean/Challenge.lean#L39-L148) · [Proof guide](../rational-arithmeticity/lean/PROOF.md)

The revised paper proves exact arithmeticity throughout the open rational interval and classifies dense rational subgroups containing a nonidentity unipotent. The entries below describe the collected edition v1.0.0.

**wingsyuyi-satori** is the author of all items. OpenAI Codex substantially assisted with mathematical development, formalization, testing and writing. These preprints share material and have not undergone independent peer review.

The [collected edition](output/pdf/lu-extensions.pdf) has 132 pages, with a [Chinese reading guide](output/pdf/lu-extensions-zh.pdf). The [18-page note](output/pdf/smilga-arithmeticity.pdf) is a focused extract. The four papers below can be read independently. Each has its own introduction, notation, bibliography and verification statement. Papers II–IV recall the same rational input. Paper III adds a treatment of the Riley boundary beyond the collected edition. Section and theorem numbers are local to each document.

| Article | Pages | Standalone pdfLaTeX source | Lean targets |
| --- | ---: | --- | --- |
| [I. Freeness and discreteness of rational matrix groups with a unipotent element](output/pdf/01-freeness.pdf) | 21 | [ZIP](output/hexagon/01-freeness-v1.0.0.zip) · [Entry point](paper/freeness.tex) | [Freeness](Palomar/Freeness/Solution.lean) |
| [II. Uniform relations for square-zero pairs and length bounds for two parabolics](output/pdf/02-uniform-relations.pdf) | 21 | [ZIP](output/hexagon/02-uniform-relations-v1.0.0.zip) · [Entry point](paper/laws.tex) | [Laws](Palomar/Laws/Solution.lean) |
| [III. Short relations and forced subwords in two-parabolic groups](output/pdf/03-short-relations.pdf) | 51 | [ZIP](output/hexagon/03-short-relations-v1.0.0.zip) · [Entry point](paper/relators.tex) | [Relators](Palomar/Relators/Solution.lean) |
| [IV. Arithmeticity and matrix membership in two-parabolic groups](output/pdf/04-arithmeticity.pdf) | 61 | [ZIP](output/hexagon/04-arithmeticity-v1.0.0.zip) · [Entry point](paper/arithmeticity.tex) | [Arithmeticity](Palomar/Arithmeticity/Solution.lean) |

## Reading by question

### I. From two unipotents to a trace progression

The [relative count](paper/relative.tex) uses a fixed real matrix box. It gives the rational theorem by reusing counting lemmas of the [original project](https://github.com/wingsyuyi-satori/lyndon-ullman/releases/tag/v1.0.0). With a trace-two second generator, the [two-generator criterion](paper/parabolic.tex) tests an arithmetic progression at the two integers closest on either side of its zero. See [the formal statement](Statement.lean#L42-L48) and the [rational specialization](Statement.lean#L50-L57) of [Yaari's question (3)](https://arxiv.org/pdf/2409.08086v3#page=15). The determinant-negative extension, converse implications for arbitrary rank, normal subgroup statements and hyperbolic actions use written arguments.

### II. One relation for a class of rings

For a nonzero integral polynomial $P$ and $Z=xy+yx$ with $x^2=y^2=0$, the [root criterion](Statement.lean#L81-L90) at order one quantifies over associative unital rings in Lean's universe zero. It requires a single nonempty reduced word on the ring side. The word may depend on the root on the complex side. The [length window](Statement.lean#L92-L102) assumes existence at order one and excludes the two unit polynomials. It gives the linear bounds for the shortest law under $P(Z)^m=0$. [Individual denominator-dependent bounds](paper/quantitative.tex) are written results.

### III. Short relations, parameter spaces and the Riley boundary

The [finite witnesses](paper/atlas.tex) distinguish polynomial degree, syllable count and letter length. The six entries from [Choi, Jo, Kim and Lee, v1](https://arxiv.org/html/2406.11378v1) have [bounds](paper/six.tex) on the first two quantities. Optimality is left open for those six intervals. For the [46 entries with denominator thirteen](paper/table13.tex), Lean verifies upper witnesses and the lower exclusions use an exact computation with a completeness argument.

The [closure result](paper/density.tex) treats [Buyalos et al., §1.3](https://arxiv.org/html/2511.10422v3), [Jang and Yi, question 4.6 and conjecture 4.7](https://arxiv.org/abs/2512.20524v3) and the openness question of [Yaari, §4](https://arxiv.org/pdf/2409.08086v3#page=14). The real and complex sets where the least syllable count is at least $n$ are open exactly for $1\le n\le10$. The discussion of [Yaari's question (4)](paper/deformation.tex) concerns arbitrary relations. It does not assert a zero proportion for shortest relations.

**Additional written section in Paper III, pp. 36–50.** For question (1) we distinguish arbitrary unit runs from repetitions of a given word. The [statement](paper/boundary.tex), [geometric input](paper/ct-geometric.tex), [norm argument](paper/boundary-expansion.tex), [language classification](paper/boundary-language.tex) and [cusp estimate](paper/cusp-rate.tex) give a proposed classification for linear words, with both orientations treated explicitly. The geometrically infinite case uses [Mj, Theorem 5.6](https://doi.org/10.1017/fmp.2017.2) and [Bowditch, preprint revised 7 January 2023, Theorem 4.5.2](https://bhbowditch.com/papers/elt.pdf#page=194). These geometric arguments and the topology of the parameter sets are outside the Lean comparison.

### IV. Arithmeticity and the first fractional translation

[Denominator lifting](Statement.lean#L173-L185) handles any nonzero reduced signed numerator once a fractional shift is given. [One integral test](Statement.lean#L159-L166) and [its existence](Statement.lean#L186-L192) apply to the membership question behind [Jang and Yi, question 3.9](https://arxiv.org/abs/2512.20524v3). The [upper-half reduction](paper/bridge.tex) gives [a formal equivalence](Statement.lean#L252-L260) between two universal assertions. The revised [translation theorem](../rational-arithmeticity/lean/review/IVSection.lean#L21-L41) gives the first assertion, so the equivalence also gives the second. See the [square-family minima](verification/SQUARES.md) and [worked example](output/pdf/04-arithmeticity.pdf#page=60).

The identification in the collected edition uses [a written proof](paper/rational.tex) with the Vaserstein–Liehl theorem. Compare [Hao, Theorem D](https://arxiv.org/pdf/2607.04580v2#page=5). The remaining [Smilga families](paper/smilga.tex), arithmeticity at [algebraic parameters](paper/arithmetic.tex), explicit [quadratic cases](paper/quadratic.tex) and [approximation by a single Galois orbit](paper/orbits.tex) are also written results.

## Build the documents

From this topic directory use a current TeX distribution with pdfLaTeX, the packages in [style.tex](paper/style.tex), Python 3.10 or later and Poppler's `pdftotext`.

```sh
python3 scripts/build_paper.py
python3 scripts/package_hexagon.py
```

The first command builds the six English documents and checks the final logs. The second packages each article as a single `main.tex`, recompiles it in a temporary directory with shell escape disabled, and compares text extracted page by page with the corresponding PDF. See the [packaging log](verification/papers.txt). ZIPs contain only the article source. The data and executable files stay in this repository. No platform acceptance is implied. For the Chinese guide, run `python3 scripts/build_guide.py` after the English build with ReportLab and the fonts listed in that script available under `LU_FONT_DIR`. No separate font files are distributed.

## Data and attribution

The witness tables live in [Lean](LUPlus/Continuant/), [Python](scripts/table13.py), [the six-input data](scripts/six.json) and [the compressed denominator-100 atlas](data/atlas100.tsv.gz). Run [the example checks](scripts/check_examples.py) and follow the [verification guide](VERIFICATION.md) for the search options. The repository [license](../LICENSE) applies to the original material. When citing a result, name the particular paper and section, and reference the [versioned project](https://github.com/wingsyuyi-satori/math-research/releases/tag/v1.0.0) for the code.
