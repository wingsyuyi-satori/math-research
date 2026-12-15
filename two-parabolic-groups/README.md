# Relations in two-parabolic groups

[Trace criterion](Statement.lean#L42-L48) · [Rational Lyndon–Ullman](Statement.lean#L18-L40) · [Square-family minima](Statement.lean#L220-L250) · [Membership reduction](Statement.lean#L252-L260) · [All 26 theorems](verification/THEOREMS.md) · [中文说明](README_zh.md)

**[Version 1.0.0](https://github.com/wingsyuyi-satori/math-research/releases/tag/v1.0.0)** by wingsyuyi-satori. OpenAI Codex assisted with the derivations, formalization, testing and writing. The manuscripts have not undergone peer review. Priority and novelty have not been established. Original material is licensed under [Apache-2.0](../LICENSE).

[Collected edition](output/pdf/lu-extensions.pdf) · [Four papers](PAPERS.md) · [Smilga families and shortest lengths](output/pdf/smilga-arithmeticity.pdf) · [中文导读](output/pdf/lu-extensions-zh.pdf) · [Verification notes](VERIFICATION.md) · [Palomar checks](Palomar/README.md)

## The original theorem as a special case

Take $X,Y\in\mathrm{SL}_2(\mathbb Q)$ with $\mathrm{tr}(Y)=2$.
Write $T=\mathrm{tr}(X)$ and $d=\mathrm{tr}(XY)-T$.
The homomorphism from the free group on two letters sending its generators to $X,Y$ is injective exactly when

$$
d\ne0 \quad\text{and}\quad |T+nd|\ge2\quad\text{for all }n\in\mathbb Z.
$$

For $d\ne0$ it suffices to check the two integers bracketing $-T/d$.
With $X=A_q=\left(\begin{smallmatrix}1&0\\q&1\end{smallmatrix}\right)$
and $Y=B=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ one gets $T=2$ and $d=q$.
For rational $0<|q|<4$ the progression enters $(-2,2)$, and the generated group is nonfree.
At $q=0$ the marked map has a kernel and the image is cyclic.
The [separate propositions](Statement.lean#L18-L48) distinguish injectivity from abstract freeness.

The counting modules under [LyndonUllman](LyndonUllman/) come from the [earlier project](https://github.com/wingsyuyi-satori/lyndon-ullman/releases/tag/v1.0.0).
[Relative growth](LUPlus/Relative/) gives the rational consequences here without importing that project's final theorem.

## Reproduce the checks

Run from the `two-parabolic-groups/` directory with Elan, Git and Python 3.10 or later. Lean and mathlib are pinned to **v4.35.0**.

```sh
lake exe cache get && lake build
lake env python verify.py --kernels
lake env python scripts/check_statements.py
python scripts/check_examples.py
```

Replace `python` with `python3` as needed. On Windows PowerShell 5.1 run the two commands joined by `&&` separately.
The second line also invokes the build. Omit `--kernels` for the source screen, build and axiom check alone.
The finite divisor proof uses kernel reduction, so allow time for a first build and for replay.
[Statement.lean](Statement.lean) imports only mathlib. [Audit.lean](Audit.lean) imports four solution modules and requests 220 explicit axiom reports. Each of the four separate Comparator Challenges uses a placeholder per question. The proof modules never import them.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The [verification directory](verification/) separates local replay evidence from the independent arithmetic calculations.

## Where to inspect each claim

| Question | Statement | Proof or calculation |
| --- | --- | --- |
| Which pairs with one trace two are free? | [Trace test and rational deformation](Statement.lean#L42-L57) | [Parabolic](LUPlus/Parabolic/) |
| When is there a single relation in every ring under a polynomial constraint? | [Universal law and length bounds](Statement.lean#L64-L102) | [Uniform](LUPlus/Uniform/) |
| Which rational parameters admit a generalized Chebyshev zero? | [Root criterion](Statement.lean#L104-L109) | [Continuants](LUPlus/Continuant/) |
| What happens to a free or virtually free group containing a nonidentity unipotent? | [Discreteness and trace gap](Statement.lean#L111-L127) | [Separation](LUPlus/Parabolic/Separation.lean) |
| What do the small denominator tables certify? | [599 pairs](Statement.lean#L129-L144) and [596 prescribed shifts](Statement.lean#L193-L196) | [Integer verification](LUPlus/Continuant/IntegerCheck.lean) and [table](LUPlus/Continuant/Atlas22.lean) |
| How can one fractional shift be used? | [Lifting and integral target](Statement.lean#L146-L196) | [Arithmetic](LUPlus/Arithmetic/) |
| Which inner values are attainable? | [Rational recurrence and spectrum](Statement.lean#L198-L218) | [Spectrum](LUPlus/Arithmetic/Spectrum.lean) |
| How short can the square-family witnesses be? | [Three minimum statements](Statement.lean#L220-L250) | [Translations](LUPlus/Arithmetic/Short.lean), [lists](LUPlus/Squares/Minimum.lean) and [degrees](LUPlus/Squares/Degree.lean) |
| Is there one universal test for fractional shifts? | [Equivalence of the universal tests](Statement.lean#L252-L260) | [Reduction](LUPlus/Bridge/Reduction.lean) |

## What the four comparisons say

The names below have the prefix `Audit.` in the [theorem index](verification/THEOREMS.md). They identify the precise part of each paper covered by the comparison. Write $L(x)$ and $U(x)$ for the lower and upper shear with off-diagonal entry $x$. Put $\Gamma(q)=\langle L(q),U(1)\rangle$ in $\mathrm{SL}_2(\mathbb Q)$. A fractional shift means $U(x)$ with $x\in\mathbb Q\setminus\mathbb Z$.

### I. Freeness and discreteness

* `oneParabolic` gives the marked trace test above, including $Y=1$ and $d=0$. The specialization `yaari` takes $X=\left(\begin{smallmatrix}1+2q&2\\q&1\end{smallmatrix}\right)$ and $Y=L(2)$. For rational $q$ the marked pair is free exactly at even integers. This addresses the rational part of [Yaari's question (3)](https://arxiv.org/pdf/2409.08086v3#page=15).
* For rational $0<|q|<4$, `rational` gives abstract non-freeness of $\Gamma(q)$ and `kernel` gives a nonidentity kernel element for every homomorphism with these generator images. `kimKoberda` gives abstract non-freeness of the subgroup generated by $L(1),U(q)$ over $\mathbb C$, in the [Kim–Koberda convention](https://arxiv.org/abs/1901.06375v4).
* `discreteFree` and `discreteVirtuallyFree` apply to any subgroup of $\mathrm{SL}_2(\mathbb Q)$ containing a nonidentity trace-two element. Freeness, or the existence of a free subgroup of finite index, implies discreteness in the usual matrix topology. There is no finite generation assumption. In the free case `cuspGap` says that $\mathrm{tr}(XYX^{-1}Y^{-1})$ equals $2$ or is at least $18$ whenever $X,Y$ belong to the subgroup and $\mathrm{tr}(Y)=2$, allowing $Y=1$.

### II. Uniform relations

Take $x^2=y^2=0$ in an associative ring with identity, and put $Z=xy+yx$. The formal quantifier uses rings in Lean's `Type`. A law is one nonempty freely reduced word in $1+x,1+y$ and their inverses, valid for every such pair in every such ring satisfying the stated constraint.

* `splitLaw` uses a finite list of rational numbers $q=a/b$ in reduced form with $b>0$. The constraint is that the product of $bZ-a$ over the list vanishes. A law exists exactly when every entry satisfies $|q|<4$. Zero, repetitions and the empty list are allowed. For the empty list the constraint forces $1=0$.
* `polynomialLaw` takes a nonzero $P\in\mathbb Z[X]$. For $P(Z)=0$ a law exists exactly when every complex root $z$ of $P$ admits a nonempty reduced relation on $L(z),U(1)$. The latter relation may depend on $z$. Constant nonzero polynomials have no roots.
* `lengthWindow` excludes $P=0,1,-1$ and assumes existence at order one. For every positive $m$ and constraint $P(Z)^m=0$, all laws have more than $m/2$ letters and some law has at most $C_P m$. Length here counts letters.

### III. Continuant zeros and short relations

For a list of nonzero signed integers, start at $(1,0)$ and send $(P,Q)$ to $(aXP-Q,P)$ at digit $a$. A zero list has final first polynomial vanishing at the indicated $u$.

* `continuants` says that for every rational $q$ and every complex $u$ with $u^2=-q$, a zero list exists exactly when $|q|<4$. This includes $q=0$ and excludes both endpoints. The sign and indexing conventions are described in [Paper III](paper/relators.tex).
* For positive reduced $q=s/t<4$ with $t\le22$, `atlas22` gives an odd zero list of length at most 51 and a nonempty alternating identity starting with $U(1)$ of even length at most 100. Each digit represents one nonzero power. These are upper bounds. For $t>1$ in this range, `fractional22` gives a fractional shift and `denominator22` gives $U(1/t)$ in $\Gamma(q)$.

### IV. Matrix membership and minima

The [revised Paper IV](../rational-arithmeticity/) proves exact rational arithmeticity and the dense subgroup classification in a separate Lean project. The results below document the earlier collected edition.

* For any integer $n\ne0$, `squareTranslation` puts $U(1/n)$ in $\Gamma((n-1)^2/n^2)$. The shift is integral for $n=\pm1$.
* Fix a reduced $q=s/t$ with signed $s\ne0$ and $t>1$, without an interval restriction. By `denominatorLifting` the existence of a fractional shift in $\Gamma(q)$ is equivalent to $U(1/t)\in\Gamma(q)$. Given such a shift, `allShifts` yields $U(a/t^k)$ and $L(sa/t^k)$ for all integers $a$ and all $k\ge0$.
* `integralTarget` takes arbitrary integers $s,t,c,d,a$ with $t\ne0$, $1+sc=td$ and $c-1-d=ta$. Then $U(1/t)$ belongs to $\Gamma(s/t)$ exactly when $\left(\begin{smallmatrix}1+sa&1+d\\s(c-d)&1+sc\end{smallmatrix}\right)$ does. For the reduced inputs of the preceding item, `prescribedTarget` supplies such $c,d,a$ and the equivalence with existence of a fractional shift.
* For the rational recurrence start at $(1,0)$ and send $(A,B)$ to $(hA+B,A)$, using $h=a$ at odd positions and $h=aq$ at even positions. All digits $a$ are nonzero integers. For rational $q\ne0$ and $x\in\mathbb Q$, `innerSpectrum` gives an odd list of length at least five ending at $(0,1)$ and having inner value $x$ exactly when $|q|<4$ and $U(x)\in\Gamma(q)$. The inner value is the first component obtained by restarting on the list with both end digits deleted.
* For positive reduced $s/t$ with $t>1$, fix any $k>0$ with $s\mid t^k-1$. By `exactEven` a fractional shift exists exactly when some even list of length at least two has final first component $1/t^k$ in the rational recurrence.
* `shortestShift`, `shortestZero` and `shortestDegree` give the three minima in the next table. The first allows either starting generator and any fractional shift. The second allows either parity in the rational recurrence. The third uses actual polynomial degree and either square root $u$.
* `parabolicReduction` compares two universal statements over reduced fractions with $t>1$. Existence of $U(1/t)$ in $\Gamma(q)$ for every signed $0<|q|<4$ is equivalent to membership of $U(1/p)L(q)U(-1/p)$ in $\Gamma(q)$ for every positive $2<q<4$, where $p$ is the least prime divisor of $t$. The [general shift theorem](../rational-arithmeticity/lean/review/IVSection.lean#L21-L41) now gives the first assertion and hence both.

## Two exact minima

For $q=\pm(n-1)^2/n^2$, $n\in\mathbb Z$, $|n|>1$, let $b$ be the fewest alternating nonzero powers representing an upper translation by a noninteger. Let $m$ be the least degree among generalized Chebyshev polynomials with nonzero integer digits having a root $u$ with $u^2=-q$. It also equals the shortest zero-list length.

| Disjoint cases | $m$ | $b$ |
| --- | ---: | ---: |
| $n=2$ | 2 | 5 |
| $n=3,4$ | 3 | 5 |
| $n=-3$ | 5 | 7 |
| Other even $n$, or $n=5$ | 5 | 5 |
| All remaining $n$ | 7 | 7 |

The exponent magnitudes are unrestricted. At $n=-3$, for instance, $(2,1,-1,1,207)$ has zero terminal value and diagonal entry $1/81$.
A fractional translation requires diagonal one. See the [guide to the exclusions](verification/SQUARES.md).

## Scope

* The [four independent articles](PAPERS.md) share preliminary material. The treatment of the entire Riley boundary in [Paper III](output/pdf/03-short-relations.pdf) is a written extension to the collected edition. It uses geometric input including a preprint of Bowditch. The comparison with Yaari's questions is explained in the [reading guide](PAPERS.md).
* The six inputs in [Choi, Jo, Kim and Lee, version 1](https://arxiv.org/html/2406.11378v1) have explicit zero lists and identity words. The [bounds](paper/six.tex) keep both minima separate. The [denominator 13 calculation](paper/table13.tex) gives exact minima for 46 reduced numerators up to 49. Its lower bounds use a written completeness argument and an integer search.
* For $s/t$ in lowest terms, $s\ne0$, $t>1$, a nonintegral upper translation yields $U(1/t)$ and all elementary powers allowed by the localized ring. The collected edition used a written generation argument. The [revised proof](../rational-arithmeticity/lean/PROOF.md) includes formal generation. The [focused note](output/pdf/smilga-arithmeticity.pdf) uses [Hao, Theorem D](https://arxiv.org/pdf/2607.04580v2#page=5) for Smilga's families.
* A separate [compressed table](data/atlas100.tsv.gz) and [checker](scripts/atlas.py) give triangular certificates for 12,172 reduced positive inputs with $2\le t\le100$ and $s<4t$. The 599-input Lean theorem uses the smaller denominator range above.
* The general existence of a nonintegral shift for **every** nonintegral rational $0<|s/t|<4$ remains unresolved here. The equivalence in `Audit.parabolicReduction` compares two global statements. It proves neither one individually. A relation alone can close with an integral exponent.

The last numbered section of the [manuscript](output/pdf/lu-extensions.pdf) gives a detailed account of what was formalized. No Riemann hypothesis or generalized Riemann hypothesis is used.
