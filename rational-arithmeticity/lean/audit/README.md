# Local verification of Paper IV

This is a reproducibility record for [the four results](../Solution.lean) named in [comparator.json](../comparator.json). All checks were run locally on one machine. The work has not been registered with Palomar as part of these checks.

## What was checked

1. **Inputs.** Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine Git package revisions were checked against the [manifest](../lake-manifest.json). The [source hashes](inputs.sha256) use UTF-8 files with LF line endings. They cover the distributed files outside this directory.
2. **Standalone Challenge.** Compiled in its own directory against the pinned libraries. No proof modules were present on its import path. The 168-line file has 11 direct Mathlib imports, complete definitions and four deliberate theorem holes. Its export includes `sorryAx`. This is expected on the statement side only.
3. **Solution.** The project was built with Lake in a separate Windows directory that started with no project build objects. During preparation we regrouped seven definitions in IVStatement to align compiler-generated auxiliary proofs with the standalone Challenge. The affected modules and their dependents were rebuilt in this directory. See the [migration notes](../provenance/migration.json). The build used a local dependency cache. It reached 165 supporting modules plus `Solution`. No `Challenge.olean` was present in that build. [Check.lean](../Check.lean) checked that the four underlying declarations and their four wrappers have the specified types. The [38 axiom reports](axioms.txt) each list exactly `propext`, `Classical.choice` and `Quot.sound`. They agreed between a Lake environment and a separate explicit library search path.
4. **Comparison.** Lean's bundled `leanexport` was run separately on `Challenge` and `Solution` using the same [list of roots](targets.txt). Four are mathematical targets. The other 33 are quotient declarations, permitted axioms and built-in targets used by Lake. [The export record](exports.json) includes the digests and the inventory of actual axiom declarations. [The replay log](comparator.txt) records statement comparison and kernel checks of these exports using Lean 4.35.0 under Ubuntu on WSL, with bubblewrap.
5. **Controls.** [Both deliberately invalid comparisons](controls.txt) returned status 1. Supplying the Challenge as a proof triggered rejection of `sorryAx`. Separately, in a disposable copy of the Challenge, a single byte in `gammaOne` was changed so that `Pi.single` selected basis vector 1 instead of 0 in zero-based indexing. This changed the stabilizer from that of the first to that of the second vector while leaving all four theorem names unchanged. For example, at q = 2 the upper shear with entry 1 fixes the first vector modulo 2 and moves the second. The altered Challenge was compiled and exported independently. Comparator rejected it against the unmodified Solution.

The Challenge was also compiled under Ubuntu without the Solution. Its independently exported statement stream matched the Windows statement stream byte for byte.

The revised manuscript, the proof guide and the metadata explain the same proof chain. The 168 Lean files, the toolchain and dependency pins, and the Comparator configuration have the exact bytes used in the verification above. The digest of the input manifest also covers explanatory documents outside `audit/` and changes with those documents. The two proof stream digests are independent of this editorial update.

## Replay inventory

| Export | Declaration records | Axioms declared | Compared results |
| --- | ---: | ---: | ---: |
| Challenge | 15,326 | 4 | 4 |
| Solution | 95,214 | 3 | 4 |

The Solution export contains both `Erdos821.Final.supply` and `PaperIV.prime_supply`. The four claims are theorems. Their defining propositions are definitions in both exports. The Solution contains no `sorryAx`. The statement comparison succeeded. The six checks requested by `--paranoid` accepted the proof export. These include the standard and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. These are six local checks. Several use code from the same Lean distribution.

The table counts declaration records in the export. The con-leche and con-ron reports give 95,214. Lean4Lean reported 95,211. A [small test](counter.txt) reproduces this difference of three with no project code. Exporting `Eq` by itself gives one inductive record and Lean4Lean reports one. Exporting the four quotient primitives gives the identical inductive record and four `quot` records. Lean4Lean reports two in total. The Solution has four `quot` records as well. The difference is consistent with counting the quotient family as one unit.

The four-root comparison and the 38 axiom inspections have different scopes. An auxiliary result inspected by `Check.lean` does not necessarily occur in the exported proof of a main claim. See the [README](../README.md) for how to build from source, and the [proof guide](../PROOF.md) for limits on correspondence with the written presentation.

## Reproducing the export digests

After `python verify.py`, run the following commands from the project root. Use an output directory that does not yet exist. Python writes the raw streams in binary mode, including on Windows.

~~~sh
python audit/reexport.py ../iv-exports
cd ../iv-exports
lake comparator --paranoid --challenge-from-export="$PWD/Challenge.ndjson" --solution-from-export="$PWD/Solution.ndjson"
~~~

The last command is for Linux with bubblewrap. The [export helper](reexport.py) uses the local pinned libraries for the Challenge and builds a separate object in the output directory. For the Solution it uses the verified project objects. It checks the source digests, names, package revisions and the SHA-256 digests of both outputs. It copies the pinned toolchain selection and the comparison policy into the new directory. These checks make it possible to compare a fresh export against [the recorded digests](exports.json). If the byte streams differ, review the local inputs and rerun the comparison from source. The kernel judgement and byte equality answer different questions.

## Submission format

Local tests included [PalomarSubmission's metadata reader](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/scripts/submission_contract.py) and [the v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json). All 168 project Lean files begin with `module`. The longest has 5,821 lines. The metadata identifies the source paper, earlier work, third-party proofs and AI assistance. See the [submission standard used for preparation](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md).

Palomar's own verification, editorial review, rendering and authorisation checks are separate. A local pass is evidence about formal statements and proofs. It gives no assurance of novelty, publication or agreement with every informal argument in the paper.
