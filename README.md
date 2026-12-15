# OddZeta v2

Lean 4 companion to Jiaming Zhang's *An Alternative Proof of the Transcendence of Odd Zeta Values and Rational Approximations by Polynomial Division*, second version, 15 December 2026.

[Theorem index](PaperIndex.md) · [Printed statements](Reports/index-statements.txt) · [Examples](Reports/Examples.md) · [Imports](OddZeta.lean) · [Audit](Audit.lean) · [Verification report](Reports/build.md)

The [v2 tag](https://github.com/Izaak217/OddZeta/tree/v2) corresponds to the second version of the paper. The Lake package version is `2.0.0`. See the [build record](Reports/build.md) for the provenance of the verified sources.

## What is formalized

The two main entry points are [the simultaneous approximation theorem](OddZeta/RaysMain.lean#L110) and [the alternative proof of joint algebraic independence](OddZeta/IntegralRows.lean). They expose the mathematical inputs on which they depend. The approximation theorem bounds two infima over all delays. A common zero-delay row achieves the two asymptotic orders and the specified denominator growth. The theorem makes no claim that two exact minimizers coincide.

The local formalization also includes the fourth-root calculation, denominator estimates, local counts and graph sieve, and the guarantees for the candidate search. It does not check every argument in the paper line by line. In particular, the geometric construction of the input data, the proofs of the external theorems, and the complete bit complexity analysis are outside the package. The [index](PaperIndex.md) points to the precise conclusions, hypotheses and intermediate definitions. Codex developed and checked the formalization.

## Mathematical premises

* **(G)** supplies [a row theory](OddZeta/BettiRows.lean), the split and relative realizations, the odd extension classes with the [integral comparison](OddZeta/IntegralRows.lean), and the fixed-line criterion. The dual and direct versions of that criterion are equivalent. A finitely generated integral group and maps detecting reduction modulo every positive power of two are part of the supplied data. [The separation argument](OddZeta/IntegralExtension.lean) and the transfer identity imply nonsplitting. The vanishing of equivariant rows is then proved. The map `IntegralExtension.Input.rows` feeds this conclusion into the older `PrimeLogs.GeometricInput` interface. The rank of the logarithmic block, including the prime $2$, is proved without (G).
* **(C)** denotes the subspace input for the [curve period field](OddZeta/CurvePeriods.lean). The application uses `Curve.CoordinateSubspace`. The [implication](OddZeta/Subspace.lean#L84) from `Curve.IntegerSubspace` specializes the finite-place forms. Neither statement is established here. On a single polynomial base the main approximation estimate uses (C) alone. In the mixed setting the independence of the slopes uses (G) as well.
* **(W)** is the [fixed-degree estimate at the logarithm of two](OddZeta/RaysMeasure.lean#L30) cited from Waldschmidt in the paper. It supplies a finite-type bound for the original grids and controls the phase candidates in Appendix A. The separate theorem [on transcendence of the logarithm of two](OddZeta/LogTwo.lean) requires none of these premises.

These letters describe external mathematical data. They are parameters of the statements where they are needed. An axiom report cannot establish their existence. No OpenAI proof library is imported. In particular the upstream result on the joint family is not a premise of the calculation in §3.

## Reproducing the checks

The [toolchain](lean-toolchain) fixes Lean 4.36.0. The [Lake configuration](lakefile.toml) fixes [Mathlib revision fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With Lean and Lake available, run the following commands in the directory containing this file.

```sh
lake update
lake exe cache get
lake build OddZeta
lake env lean -j1 -DElab.async=false -DwarningAsError=true Audit.lean
```

The first two commands require access to the dependencies unless they are already cached. Each of the 430 imported modules runs `#lint+ docBlameThm`. The separate audit reads full declaration bodies, rejects unsafe declarations and new project axioms, and rejects logical dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The declaration count includes compiler-generated entries. See [the build record](Reports/build.md) for the local build method with a pre-existing pinned Mathlib installation, [the module ledger](Reports/modules.tsv) for hashes and lint summaries, and [the audit output](Reports/lint-Audit.txt) for printed statements.

## Executable functions

* [`OddZeta.Asym.Ray.Executable.choose`](OddZeta/RaysExecutable.lean#L87) selects an index on an integer block using the rational trials. The general theorem allows real block endpoints. Its asymptotic threshold is not computed by this function.
* [`OddZeta.Search.Split.batch`](OddZeta/SearchMatrixBatch.lean) returns a finite set of triples for a terminal order. At sufficiently large orders the set includes all solutions of the cost inequality in Appendix A. The output is a list of candidates. The logarithmic total-size estimate invokes (W). See [the reference version](OddZeta/SearchTheorem.lean) for the denominator separation property.
* [The cost calculation](OddZeta/SearchCost.lean) sums explicit charges under assumptions on the price of arithmetic operations. It provides no benchmark for Lean's evaluator.

### Evaluation of rational data

OddZeta v2 shares the five coefficients of each [matrix entry](OddZeta/SearchMatrix.lean#L40) and the coefficients of the [rational row](OddZeta/SearchEval.lean#L115) using compiler annotations. It stores previous centered moments in a finite table. Lean proves [agreement with the original recurrence](OddZeta/PhaseCumulants.lean#L139) for all orders and all five coefficients. These changes preserve the input parameters, the mathematical definitions of the tests and the conclusions in the index.

## Source attribution

The definitions of iterated integrals and the period field in [CurvePeriods](OddZeta/CurvePeriods.lean) and the formulation of the integer subspace statement in [Subspace](OddZeta/Subspace.lean) are adapted to this project's notation and interfaces from [OpenAI, math, revision 0a7d702ba75d](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean). The [upstream license](LICENSE-OpenAI-math.txt) accompanies that material.
