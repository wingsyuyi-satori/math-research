# Verification guide for v1.0.0

[26 theorem interfaces](verification/THEOREMS.md) · [220 axiom reports](verification/axioms.txt) · [Proof replay](verification/replay.txt) · [Palomar preflight](Palomar/README.md) · [Actions runs](https://github.com/wingsyuyi-satori/math-research/actions/workflows/verify.yml)

## Clean checkout

Use Git, [Elan](https://github.com/leanprover/elan) and ordinary Python 3.10 or later, with assertions enabled. The proof and calculation checks use the Python standard library. Typesetting is optional.

```sh
git clone --branch v1.0.0 --depth 1 https://github.com/wingsyuyi-satori/math-research.git
cd math-research/two-parabolic-groups
lake exe cache get && lake build
lake env python3 verify.py --kernels
lake env python3 scripts/check_statements.py
python3 scripts/check_examples.py
```

Windows users can use `python` for `python3`. Run `lake exe cache get` and `lake build` on separate lines in Windows PowerShell 5.1. The verification command rebuilds stale modules. Omitting `--kernels` keeps the project build, source scan and axiom check. On a fresh machine allow substantial time and disk space for mathlib, compilation, the finite divisor argument and kernel replay. None of the project modules or proof exports comes from a repository build cache.

| Input | Pinned revision |
| --- | --- |
| [Lean 4.35.0](lean-toolchain) | [eb6cafb7290e8bd5f2937522d8d804f58f02bafc](https://github.com/leanprover/lean4/commit/eb6cafb7290e8bd5f2937522d8d804f58f02bafc) |
| [mathlib v4.35.0](lakefile.toml) | [56a005855ea17e0b0958f73ec801ae140b0a1679](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| All nine Git dependencies | [Lock file](lake-manifest.json) · [Revision checks](verification/dependencies.txt) |

Run `python3 scripts/check_dependencies.py` to compare the nine checkouts with the lock and check for changes to tracked files. The local Windows replay used existing Git mirrors checked against those revisions, with Lake path overrides and no changes to the released lock. The [public workflow](../.github/workflows/verify.yml) uses a fresh Ubuntu 24.04 checkout, downloads the cache for the imported mathlib modules and checks the lock before building the proofs.

## What the checks establish

1. [Statement.lean](Statement.lean) imports only mathlib and defines 26 propositions. The four [solution files](Palomar/) prove `Audit.x : Statement.x`. [check_statements.py](scripts/check_statements.py) compares the name lists and asks a fresh Lean process to type-check every `example : Statement.x := Audit.x`. This catches extra hypotheses on a wrapper. The quantifiers and restrictions inside each proposition are visible in its definition.
2. [verify.py](verify.py) screens 128 proof and audit files for holes, extra axioms and other shortcuts including `native_decide`. It also checks each separately maintained Comparator question. Only the 26 configured placeholder lines in four `Challenge.lean` files are allowed. Each question imports only mathlib. The solution modules and [Audit.lean](Audit.lean) do not import any Challenge. No question placeholder can be used in the audited proof export.
3. The explicit target list must match exactly the 220 individual `#print axioms` results. The allowed set is `propext`, `Classical.choice`, `Quot.sound`. The text scan is a supplementary check. The exported proof dependencies and kernel replays give the stronger check of the proof terms.
4. The export step uses `leanexport Audit -- ...` for all 220 names. The script checks the Lean revision and format, the presence of every target theorem, the three allowed axioms, and the four primitive quotient records. It hashes the entire NDJSON stream and checks the hash before and after each replay.
5. Six tools from the pinned toolchain replay that stream. They are `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-ron` and `con-leche`. The two Lean checker modes share an implementation. The count from lean4lean is smaller by three since it counts the four quotient records as one declaration. A nonzero exit or a mismatched declaration count where reported fails the job.

The Windows log for this release records 54,440 declarations and 456,444,524 bytes. The local SHA-256 of the export is

```text
cde4da54df66040587114a313642852de9a2feaa2507eaabfc6f4bb861a9f22f
```

Each CI run computes its own digest and passes the same export to six parallel jobs. Across machines the byte order of an export can depend on the build. Within a run an unexpected change fails verification. For a separate build and replay use `lake env python3 verify.py --export-only` followed by `python3 verify.py --replay PATH --sha256 DIGEST --checker con-ron`, replacing the path and digest by the printed values. The full command at the top runs all six locally, sequentially.

### Testing the audit scripts

Run `python3 scripts/test_verification.py -v` to exercise twenty-four negative cases and their unmodified controls. These tests simulate changes to the proof sources, import paths, question files, theorem signatures, README names, axiom transcripts, digest and archive in memory or in a temporary directory. They check the behavior of the scripts. The separate build and replay steps perform the actual Lean checks.

## Finite evidence and limitations

The [example log](verification/examples.txt) and [regeneration log](verification/atlas.txt) concern exact computations. To repeat the full table search, run

```sh
python3 scripts/atlas.py --search22 --search100
```

The smaller table supplies Lean witnesses for 599 pairs. In the larger range 12,172 triangular certificates are verified separately by integer arithmetic. The [square minima](verification/SQUARES.md) include the bounded sieve in the Lean kernel. The denominator-thirteen lower bounds use the search and its mathematical completeness argument. Further distinctions appear in the [paper index](PAPERS.md).

A kernel check certifies the formal propositions with their stated definitions. A successful comparison checks agreement with the supplied question files. Neither decides the interpretation of a published conjecture, validates the informal parts of a manuscript, resolves novelty or constitutes editorial acceptance.

## Archive integrity

Run `python3 scripts/check_materials.py` to match the four single-file TeX archives to the checked-in sources, check the public theorem links and inspect document paths. It also checks the case-sensitive project imports against the archive manifest. Following the single-module imports in these sources from `Audit` reaches all four solutions and no question file. This text check supplements the check of actual proof dependencies in the export. It requires no TeX. See [PAPERS.md](PAPERS.md) for the separate compilation and PDF text comparison.

From this directory run `python3 scripts/check_archive.py` on the extracted release or a checkout using the repository's LF settings. To check the versioned asset directly, run `python3 scripts/check_archive.py /path/to/math-research-v1.0.0.zip`. The latter checks every member and rejects extras, duplicate names and a different manifest. This test targets the explicitly attached archive with the prefix `math-research/`. GitHub's automatically generated source downloads use a different prefix. Compare the separate release checksum file with a trusted copy of the release metadata for provenance.
