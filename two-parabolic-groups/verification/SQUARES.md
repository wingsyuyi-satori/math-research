# Checking the two square-family minima

Take $q=\pm(n-1)^2/n^2$ with $n\in\mathbb Z$ and $|n|>1$. The sign **inside** the square is fixed by $n$. The two choices in front of the fraction are allowed independently.

| Input | Least number of powers for a fractional upper shift | Least zero-list length and actual degree |
| --- | ---: | ---: |
| $n=2$ | 5 | 2 |
| $n=3,4$ | 5 | 3 |
| $n=-3$ | 7 | 5 |
| Other even $n$, or $n=5$ | 5 | 5 |
| All remaining inputs | 7 | 7 |

## What is minimized

1. [`shortestShift`](../Statement.lean#L220-L228) takes both starting generators, unrestricted nonzero integer exponents and **any** nonintegral target $U(x)$. One power counts as one syllable. See the [shift proof](../LUPlus/Arithmetic/Short.lean).
2. [`shortestZero`](../Statement.lean#L230-L238) takes lists of either parity and asks only for a zero of a rational recurrence. At $n=-3$ the five digits $(2,1,-1,1,207)$ give zero at $q=16/9$ with preceding value $1/81$. An upper translation needs diagonal one. The proof of the minimum is in [Minimum.lean](../LUPlus/Squares/Minimum.lean).
3. [`shortestDegree`](../Statement.lean#L239-L250) builds the integral polynomial by recursion, tests a root $u$ satisfying $u^2=-q$ and minimizes `natDegree`. [Degree.lean](../LUPlus/Squares/Degree.lean) passes from lists to actual degree using the leading coefficient and the two evaluation rules in [Polynomial.lean](../LUPlus/Continuant/Polynomial.lean).

## How the five-term exclusion works

The main cost in the lower bound is ruling out all five nonzero digits simultaneously. There is no user-supplied search cutoff on the digits.

- [Clear.lean](../LUPlus/Squares/Clear.lean) and [Five.lean](../LUPlus/Squares/Five.lean) give algebraic reductions and the final exclusion. [SieveSound.lean](../LUPlus/Squares/SieveSound.lean) justifies the divisor tests. [SieveBatches.lean](../LUPlus/Squares/SieveBatches.lean) discharges the finite range by kernel reduction in 90 batches. [Prefix.lean](../LUPlus/Squares/Prefix.lean) handles the remaining exceptional prefixes.
- At $|n|\ge 18000$ see [Central.lean](../LUPlus/Squares/Central.lean), [Sum.lean](../LUPlus/Squares/Sum.lean), [Asym.lean](../LUPlus/Squares/Asym.lean) and [FiveLarge.lean](../LUPlus/Squares/FiveLarge.lean). The [audit](../Audit.lean) requests explicit reports for the reduction and exclusions.
- [The written calculation](../paper/diagonal-length.tex) and [the translation argument](../paper/short-shift.tex) explain the distinct targets. The separate Python checks `python3 scripts/squares.py` and `python3 scripts/five.py` require no Lean data as proof inputs. Lean can be built without running either program.

All three proof interfaces are in the [arithmetic solution](../Palomar/Arithmeticity/Solution.lean#L45-L56). See the [verification instructions](../VERIFICATION.md) for the complete audit.
