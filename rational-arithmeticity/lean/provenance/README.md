# Provenance of the arithmeticity development

## Matrix groups

The project maintainer is wingsyuyi-satori. OpenAI Codex assisted substantially in the mathematics, writing, formalization, testing and preparation of this project. The two statements are those of the companion paper *Arithmeticity of rational two-parabolic groups*. See [the theorem excerpt](../review/manuscript-statements.tex), the separate [Challenge](../Challenge.lean) and [metadata](../formalization.yaml).

The [earlier collected edition](https://github.com/wingsyuyi-satori/math-research/tree/07ba67bd29e89681d6d0872b249773ffd6c35690/two-parabolic-groups) included an arithmeticity reduction. It left open how to produce the first nonintegral translation for every admissible rational parameter. Here the proof of this step, the identification of the generated group and the dense-subgroup argument are compiled in the project.

The declaration maps [base.json](base.json) and [argument.json](argument.json) describe the local regrouping of earlier matrix calculations and the subsequent proof modules. These are source maps. They are not build inputs or mathematical assumptions.

## The shifted-prime input

Paper IV uses the smooth shifted-prime theorem of [OpenAI, *Weighted dilation graphs, smooth shifted primes and totient fibers*](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026), Theorem 1.2. The Lean proof was adapted from [Yao Xu, *Large totient fibers (Erdős Problem 821), in Lean 4*](https://github.com/cadamcat/totient-fibers-lean4/tree/dfce35707a67fce7362cb2bd95af8b80a0b0373e), release v1.0.0, through [`Erdos821.Final.supply`](https://github.com/cadamcat/totient-fibers-lean4/blob/dfce35707a67fce7362cb2bd95af8b80a0b0373e/Erdos821/Final/Assembly.lean). The application to the totient problem is unnecessary here.

| Source | Content used | Revision |
| --- | --- | --- |
| [Yao Xu](https://github.com/cadamcat/totient-fibers-lean4) | 934 modules from Erdos821 | `dfce35707a67fce7362cb2bd95af8b80a0b0373e` |
| [OpenAI math, Lean library](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean) | 71 modules from EgyptianFractions, PrimeGaps and TwoPoint | `adc7f1241b42e322a6451854ab7e4b4c146bf78a` |
| [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) with the [OpenAI compatibility patch](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/patches/PrimeNumberTheoremAnd-lean4341.patch) | The two files EulerMaclaurin and MertensClassical as added by the patch | Base revision `c39a751132c88b6e8080b74c74023fd95b3d8be0` |

The adaptation to Lean and Mathlib 4.35.0 ends the final assembly after the shifted-prime result. The [module map](upstream-modules.json) records 934 Xu and 71 OpenAI modules combined into 78 files. Two more files collect common imports and the two modules for the classical Mertens estimates. [Original source digests](upstream-sha.json) and [compatibility changes](patches.json) document the earlier port. Source comments mark the original module boundaries.

For this submission all project sources use Lean's module system. The 80 number-theory files, two end-stage proof files and four review files were migrated to module headers, public imports and exposed definitions. The older tactic spelling for negation pushing was updated. Six auxiliary lemmas whose signatures use private definitions now have file-local visibility. Their proofs and types are unchanged. In XU066, two final `rfl` calls were removed after `dsimp` had already closed the goals in the module build. Some uses of Mathlib declarations previously reached through private imports now have explicit imports. [Migration details](migration.json) record the extra dependencies. The original two column tests now occur together in IVStatement.lean. Lean can then share the same generated proof for the index 0 in Fin 2 in each test, as it does in the standalone Challenge. The residue and congruence definitions also share the instance proof for the rational subring. Both quotient-ring theorem statements remain in IVStandard.lean. This reorganization leaves the 23 mathematical definitions unchanged. The [migration record](modules.json) lists UTF-8, LF-normalized file hashes before and after this step. The alternate Challenge and the Solution are separate from these 165 files. All adapted source code is present. The upstream checkouts and the prior project's compiled objects are unnecessary for the build.

## Credits and licenses

See the [project license](../LICENSE), [notice](../NOTICE), [Xu license](xu-LICENSE), [Xu notice](xu-NOTICE), [contributors](xu-AUTHORS.md), [citation metadata](xu-CITATION.cff), [third-party notes](xu-THIRD_PARTY.md) and [OpenAI license](openai-LICENSE). The preserved notices describe their original repositories. This adapted package includes OpenAI library code and excludes the separate Formal Conjectures challenge and fidelity files. Lean, Mathlib and their package dependencies are fetched separately for a source build.
