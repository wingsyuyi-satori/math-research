# Verification of the signed Nagell–Ljunggren preprint

[Paper](paper/signed-nagell-ljunggren.pdf) · [Final theorem types](lean/SignedNL/Main.lean) · [Lean audit](lean/Audit.lean) · [Local verification record](verification/axioms.txt)

## What is proved

Lean checks two conditional implications. All declaration names in this document are in the `SignedNL` namespace.

| Result | Explicit mathematical inputs |
| --- | --- |
| `theorem_1_2` and `prime_of_small_multiplicity` | The specialized spectral and local input `Hypothesis21` |
| `theorem_1_1`, `signed_nagell_ljunggren` and `signed_quotient` | `Hypothesis21` and `BennettLevin` |
| `no_cube`, `no_fifth`, `no_large_exp`, `known_solves` | Only the elementary conditions in the individual statements |

The final statement expands the geometric sum and the solution set. For $x,y\in\mathbb Z$, $|x|,|y|>1$, $n>2$ and $q\ge 2$, the equation holds exactly for

$$
(3,\pm11,5,2),\quad (7,\pm20,4,2),\quad (18,7,3,3),\quad (-19,7,3,3).
$$

Both square-root signs are included. `repunit_quotient` verifies exact division by $x-1$ for either sign of $x$. In the multiplicity argument $N$ denotes the absolute value of the sum. `positive_coprime` and `multiplicity_value` show that $N$ equals the signed quotient for $\gcd(n,6)=1$.

## What is assumed

### Spectral and local input

[Hypothesis21](lean/SignedNL/Spectral.lean) records the use of Hypothesis 2.1 in this argument. It uses only the two profiles of the paper, the hexagonal metric, constant nonrational marks and integral unimodular flag bases. Its meaning can be read without any reference to solutions of the Diophantine equation.

* For a finite set of algebraic marks, take a common system of finite places with nonnegative weights summing to one over each prime. The coordinates are in an algebraic closure of $\mathbb Q$. The local data include a normalized order and a map into a valued coefficient field. The common system models the choice of one finite Galois field of definition.
* [FirstOrder](lean/SignedNL/FirstOrder.lean) uses an integral error for subtraction of integral arguments and a logarithmically integral error for the product rule. The file derives the bounds for integers, quotients, powers and extracting roots used by the local argument.
* [Unrestricted](lean/SignedNL/Spectral.lean) applies to each constant mark separately. An admissible reading specifies a flag, a weight, the scale of the row, the contact lower bound and the first-order lower bound. The input supplies integrated pivots satisfying the unrestricted inequality with capped flag charge, scalar correction, and the positive reflection bound. Outside the finite set the proof supplies integral charts with zero weight and integral derivative.
* [PivotLaw](lean/SignedNL/Separation.lean) states the isolated one- and two-layer bounds with separation, and the two zero-weight improvements on profile $X$. In the formalization the cubic estimate near a sign is derived directly from the first-order rules.

The intended sources are OpenAI’s [absolute spectral height paper, Theorem 3.3 and Section 2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex) and [Beal paper, Sections 3–6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex). The identification of the specialized interface with consequences of these papers remains a mathematical assumption. The project does not import a proof of this interface. In particular, the [published Lean guide for Beal](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) describes a different formalization.

### Classical reduction

[BennettLevin](lean/SignedNL/Statement.lean) records the part of [Bennett and Levin, Proposition 1](https://arxiv.org/pdf/1312.4037#page=2) used for a solution outside the listed families. It asserts that $q$ is odd and at least three, $n\ge 5$ with $\gcd(n,6)=1$, and $|x|\ge 10^4$. The classification uses this assumption only in the exclusion of additional solutions. The multiplicity theorem is independent of it.

## Proof map

| Paper | Lean files | Checks |
| --- | --- | --- |
| §2 | [Arch](lean/SignedNL/Arch.lean), [Flags](lean/SignedNL/Flags.lean), [Fibre](lean/SignedNL/Fibre.lean) | The metric identity, nonrationality, the six integral flags, the six distinct roots and the averaged bound. |
| §§2–3 | [Separation](lean/SignedNL/Separation.lean), [Spectral](lean/SignedNL/Spectral.lean), [Global](lean/SignedNL/Global.lean) | Integration of the isolated tests, the finite height, the single flag charge and summation with normalized local degrees. |
| §3 | [ArchForms](lean/SignedNL/ArchForms.lean), [Scalar](lean/SignedNL/Scalar.lean), [FeeTable](lean/SignedNL/FeeTable.lean) | The archimedean kernels in reciprocal coordinates and the reduction of the prime-power overlap sum to ratios $2,3,4$. |
| §3 | [Gamma](lean/SignedNL/Gamma.lean), [LogCertificate](lean/SignedNL/LogCertificate.lean), [Table](lean/SignedNL/Table.lean) | The bound on $\gamma+\log(2\pi)$, rational log enclosures and all five pairs of local rates. |
| §4 | [Signs](lean/SignedNL/Signs.lean), [Nearest](lean/SignedNL/Nearest.lean), [Dyadic](lean/SignedNL/Dyadic.lean), [Third](lean/SignedNL/Third.lean) | Local orientation, the closest root, and the equations at two and three. |
| §4 | [Contact](lean/SignedNL/Contact.lean), [PairRate](lean/SignedNL/PairRate.lean), [Realize](lean/SignedNL/Realize.lean), [Local](lean/SignedNL/Local.lean) | Construction of charts and bounds in every case. No coprimality between $N$ and $D$ is needed. |
| §5 | [Orders](lean/SignedNL/Orders.lean), [Sum](lean/SignedNL/Sum.lean), [Height](lean/SignedNL/Height.lean) | Prime support, logarithmic summation, the strict bounds $92.206$ and $13.872$, then $2^{140}$ and $2^{21}$. |
| §6 | [Cube](lean/SignedNL/Cube.lean), [Fifth](lean/SignedNL/Fifth.lean), [Large](lean/SignedNL/Large.lean) | The signed cube obstruction and both finite obstructions, including the algebraic reductions leading to the congruences. |
| §§1, 5–6 | [Assembly](lean/SignedNL/Assembly.lean), [Reduction](lean/SignedNL/Reduction.lean), [Main](lean/SignedNL/Main.lean) | Derivation of the comparison, both main theorems and the expanded signed equivalence. |

`Profile.reciprocal` checks that the frequency intervals in the local tests and the reciprocal intervals in the global forms specify the same profiles.

The formal proof uses a simplification of the averaging step. At every place each opposite pair $U,-U$ admits the required lower bound. The orientation of the pair may change with the place. The same two marks are used globally, each with its own spectral inequality. This proves the bound using any one pair. `master` also verifies the full six-root mean. Reducibility of $X^6-x^n$ poses no restriction.

## Reproduction

Use the [commands in the topic README](README.md#reproduce-the-checks). The Lean toolchain and [Lake manifest](lean/lake-manifest.json) fix the compiler and dependency revisions. The two independent Python calculations are supplementary.

The [audit](lean/Audit.lean) prints 42 theorem and definition checks, the transitive axioms and the definitions of both external inputs. [verify.py](lean/verify.py) checks the list of requested declarations and rejects unexpected axioms. With `--replay` it also replays every project module using Lean’s kernel with its imports. This is an additional check with the same kernel. It does not verify the external references or independently certify the compiler.

The verification paragraph in the submitted preprint describes the checks available on 16 December 2026 at submission. The larger formalization is an accompanying repository update.
