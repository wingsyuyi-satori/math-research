# Comparing the formal statements

[Top-level propositions](../Statement.lean) · [Theorem index](../verification/THEOREMS.md) · [Mechanical workflow](../../.github/workflows/palomar.yml) · [Workflow runs](https://github.com/wingsyuyi-satori/math-research/actions/workflows/palomar.yml)

The four sets of target names are disjoint. Each comparison stands on its own. The project path is `two-parabolic-groups` from the repository root. The two input paths in each row are relative to that same root.

| Article | Count | Comparator configuration | Formalization metadata |
| --- | ---: | --- | --- |
| I | 8 | [`two-parabolic-groups/Palomar/Freeness/comparator.json`](Freeness/comparator.json) | [`two-parabolic-groups/Palomar/Freeness/formalization.yaml`](Freeness/formalization.yaml) |
| II | 3 | [`two-parabolic-groups/Palomar/Laws/comparator.json`](Laws/comparator.json) | [`two-parabolic-groups/Palomar/Laws/formalization.yaml`](Laws/formalization.yaml) |
| III | 4 | [`two-parabolic-groups/Palomar/Relators/comparator.json`](Relators/comparator.json) | [`two-parabolic-groups/Palomar/Relators/formalization.yaml`](Relators/formalization.yaml) |
| IV | 11 | [`two-parabolic-groups/Palomar/Arithmeticity/comparator.json`](Arithmeticity/comparator.json) | [`two-parabolic-groups/Palomar/Arithmeticity/formalization.yaml`](Arithmeticity/formalization.yaml) |

The metadata uses [formalization.yaml v0.4](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json). Each file identifies the human author and responsible maintainer, credits Codex, describes the formalization boundary and specifies `Apache-2.0` to match the single [root license](../../LICENSE).

## How to inspect a comparison

Read, for example, [Freeness/Challenge.lean](Freeness/Challenge.lean) and [Freeness/Solution.lean](Freeness/Solution.lean). The first is a standalone problem specification importing only mathlib. Its `by sorry` lines mark the exact questions for Comparator. The second imports the public definitions and implements the proofs without importing the questions. The Comparator input lists the target names and the permitted axioms.

In the Relators and Arithmeticity question modules, the definitions include a copy of `Statement.rational` to preserve the names Lean gives to shared determinant proofs when it elaborates the two generator matrices. It is a definition of a proposition. Neither a proof nor a hypothesis of that proposition enters the comparison through this copy.

The ordinary [build](../VERIFICATION.md) exercises the solutions. On Linux with the pinned Lean installation and working Bubblewrap isolation, an additional local check is

```sh
cd two-parabolic-groups
lake env python3 scripts/compare.py all --kernels
```

The script can also take one of `Freeness`, `Laws`, `Relators`, `Arithmeticity`. It exports each question and corresponding solution separately and runs Comparator. The extra flag replays the solution with the bundled con-ron and NanoDa. The [local summary](../verification/comparisons.txt) records the Windows test with `--trusted-local-exports` for exports created on the same machine. Windows lacks Linux isolation. That option is for trusted local material only and is absent from the hosted preflight. Local tool versions, build isolation and limits can differ from those used by the registry.

## Hosted mechanical preflight

The dispatch-only [workflow](../../.github/workflows/palomar.yml) calls the [upstream reusable workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/.github/workflows/submission.yml) on the selected commit. It pins the same upstream SHA in `uses` and `pipeline_commit`. To reproduce, select **Palomar mechanical preflight** under Actions, choose the release ref and supply the caller's truthful relationship to the project. Each job uses mode `full` and profile `palomar-standard-v1`.

The [upstream guide](https://github.com/PalomarRegistry/PalomarSubmission#readme) describes the protected question build, separate solution build, export comparison, Lean kernel acceptance and the required second kernel. Con-ron decides when it can. Con-leche handles documented inability to decide, including resource limits, and cannot overturn a rejection. NanoDa is an additional check with specific allowable skips. Inspect the machine-readable reports as well as the Actions conclusion.

A preflight issues no registration request. It omits Challenge rendering and editorial review. It provides no assurance of acceptance, mathematical novelty or agreement with an informal claim. See the [registry policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [submission information](https://submit.palomar-registry.org/llms.txt) for the separate process and its lasting public record.
