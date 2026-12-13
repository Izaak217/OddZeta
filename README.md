# OddZeta 0.2.0

Companion to Jiaming Zhang, *A Conditional Proof of the Transcendence of Odd Zeta Values and Rational Approximations by Polynomial Division*, v9.

Codex developed and checked this Lean 4 formalization. It covers selected results. The algebraic independence and approximation theorems retain the inputs listed below.

## Reproduction

Use Lean 4.36.0 and [Mathlib at fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The exact revision is pinned in `lakefile.toml`. In a checkout with the required dependencies available, run

```sh
lake build OddZeta
lake env lean -DwarningAsError=true Audit.lean
```

For a new checkout, resolve the pinned dependencies first with `lake update` and fetch the matching Mathlib cache with `lake exe cache get`. A low-memory machine may need to limit parallelism or compile the modules sequentially. The local verification used the Lean executable directly with the pinned Mathlib and its dependencies on `LEAN_PATH`. The initial directory contained no OddZeta build products. Compile the modules in the import order in `OddZeta.lean`, followed by that file and `Audit.lean`. The flags and environment versions are in [the build report](Reports/build.txt).

Each chapter ends with `#lint+ docBlameThm`. [Audit.lean](Audit.lean) enumerates the constants imported from all 28 project chapters, rejects project axioms and unsafe declarations, and rejects axiom dependencies other than `propext`, `Classical.choice` and `Quot.sound`. It also displays selected theorem types and individual axiom lists. See [the audit output](Reports/lint-Audit.txt). The allowed logical axioms do not discharge mathematical hypotheses appearing as parameters.

## Reading the hypotheses

* **(G)** in Appendix A is a shorthand for the coordinate inputs to Section 3. A [RowTheory](OddZeta/BettiRows.lean) specifies admissible pairs of arithmetic and comparison rows and their closure under symmetric powers and tensor products. Its fixed-line test is a proposition. In [Realizations](OddZeta/Realizations.lean), `PrimeLogs.GeometricInput` supplies admissibility of the split, relative and odd rows, the representation law for the odd extensions and the two Hom-space inclusions. The equivalence of the two action conventions is `RowTheory.dual_iff`.
* The formalization constructs the dyadic Kummer coordinates on the chosen positive roots. The rank computation, including the prime 2 and restriction to finite-index subgroups, needs no period conjecture. The paper supplies the passage from the geometry and (F) to the row data and the test. This includes the geometric identification of the relative-pair action, comparison on diagrams, and the fullness assertion for morphisms to the trivial object. There is no formal derivation here of the cited geometric theorems or of (F). In particular the derivation of nonsplitting uses the supplied filtered and full inclusions.
* **(C)** is `Curve.CoordinateSubspace` in [Subspace](OddZeta/Subspace.lean). The real and finite-place forms, sup norm and exceptional rational subspaces are specified there. `Curve.IntegerSubspace.toCoordinate` derives this hypothesis from the stronger external statement, itself a parameter. The local definitions of the field and of that stronger statement follow [the source cited in the article](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean). No OpenAI proof library is imported.
* The input for the count of reduced fractions can be weakened to a strip estimate, as in `Curve.RidoutStrip.prescribed`. The classical Ridout theorem for algebraic targets is cited in the text. The reduction from primitive pairs is proved as `Curve.ridout_iff_primitive`.
* `LogTwo.transcendental` provides the logarithm input from the polynomial approximation lemma in Mathlib and a Galois-invariant finite sum. Neither (G) nor (C) is used. The statements labeled unconditional in Theorem 1.1 have neither input.

## Conventions

The common prefix is `OddZeta.`. The coefficient index is `k = s − 3`. In the integral of an arbitrary polynomial the index is `d = s − 1`. In the principal-part arrays an index starting at zero denotes a pole of order one greater. `Kernel.J k u n` and `Kernel.R k u n` have starting index `u` and order parameter `n`. The phase is `Kernel.gridPhase k 0 n`. `Asym.gridFamily` takes the actual orders. A minimum with a factor of the form X raised to o(1) is expressed by bounds for every positive loss, including an attaining witness for the upper estimate.

## Guide to the verified results

| Result | Declaration | Additional inputs |
| --- | --- | --- |
| Thm. 1.1, first part | [`Asym.seventh_unconditional`](OddZeta/JointEstimates.lean) | None |
| Thm. 1.1, second part | [`Asym.seventh_conditional`](OddZeta/JointEstimates.lean) | (C) |
| Thm. 1.2 | [`Asym.joint_distribution`](OddZeta/JointEstimates.lean) | (C) |
| Thm. 1.3 | [`Curve.CoordinateSubspace.prescribed`](OddZeta/Prescribed.lean) | (C) |
| Prop. 2.2 | [`Kernel.two_integrals`](OddZeta/Integrals.lean) | None |
| Prop. 2.4, (2.10) | [`Kernel.Den.step_start`](OddZeta/Arithmetic.lean) | None |
| Prop. 2.4, (2.11) | [`Kernel.Den.step_order`](OddZeta/Arithmetic.lean) | None |
| Prop. 2.5, error | [`Kernel.Entropy.uniform`](OddZeta/CoefficientBounds.lean) | None |
| Prop. 2.5, optimum | [`Kernel.Entropy.optimal_iff`](OddZeta/CoefficientBounds.lean) | None |
| Thm. 3.1, 2π i | [`PrimeLogs.GeometricInput.complex_dual`](OddZeta/Realizations.lean) | (G) |
| Thm. 3.1, π | [`PrimeLogs.GeometricInput.joint_dual`](OddZeta/Realizations.lean) | (G) |
| Lemma 3.2 | [`PrimeLogs.prime_rank_restricted`](OddZeta/Realizations.lean) | None |
| §3.7, ζ(7) | [`PrimeLogs.GeometricInput.seventh_dual`](OddZeta/Realizations.lean) | (G) |
| Cor. 3.3 | [`Kernel.joint_errors`](OddZeta/Fractions.lean) | (G) |
| Prop. 4.1 | [`Asym.diagonal_expansion`](OddZeta/JointEstimates.lean) | None |
| Cor. 4.2 | [`Asym.unconditional_distribution`](OddZeta/JointEstimates.lean) | None |
| Thm. 5.1, (5.1) | [`Kernel.Den.adjacent_rows`](OddZeta/Congruences.lean) | None |
| Thm. 5.1, density one | [`Approx.density_one`](OddZeta/Quadratic.lean) | None |
| Thm. 5.1, m_0=m_1=0 | [`Kernel.Den.primitive_uncorrected`](OddZeta/Gap.lean) | None |
| Thm. 5.1, all large n, all m_e | [`Approx.every_correction`](OddZeta/Quadratic.lean) | (C) |
| Lemma 5.3, (5.3) | [`Kernel.Den.full_window`](OddZeta/Congruences.lean) | None |
| Lemmas 5.2–5.3, valuations | [`Kernel.Den.row_valuations`](OddZeta/Congruences.lean) | None |
| Lemma 6.1 | [`Approx.quadratic`](OddZeta/Quadratic.lean) | (C) |
| Prop. 6.2 | [`Approx.product`](OddZeta/Quadratic.lean) | (C) |
| Cor. 6.3 | [`Approx.rounding`](OddZeta/Quadratic.lean) | (C) |
| Cor. 7.2 | [`Asym.selection_hits`](OddZeta/JointEstimates.lean) | (C) |
| Prop. 9.1 | [`Curve.curve_formula`](OddZeta/Prescribed.lean) | None |
| Cor. 9.2, given irrationality | [`Curve.CoordinateSubspace.seven_of_irrational`](OddZeta/Subspace.lean) | (C) |
| Cor. 9.2, all assertions | [`Curve.CoordinateSubspace.seven_corollary`](OddZeta/Prescribed.lean) | (G), (C) |
| Cor. 9.3 | [`Curve.CoordinateSubspace.mixed_corollary`](OddZeta/Mixed.lean) | (G), (C) |

Some arguments use different intermediate lemmas. The error estimate in Proposition 2.5 uses finite binomial and coefficient inequalities. The denominator bound is obtained from finite primorial divisibility. In Section 7 a finite Fourier kernel supplies the counting estimate. In Section 8 a primitive short vector and the maximum norm replace Euclidean shortest-vector reduction.

In Corollary 9.2, `Curve.CoordinateSubspace.seven_from_irrational` requires only (C) and irrationality of the single real value. The variant `seven_corollary` supplies this premise from the geometric inputs. The unconditional loop identity by itself does not prove irrationality.

## Source attribution

The definitions of iterated integrals and the period field in [CurvePeriods](OddZeta/CurvePeriods.lean) and the formulation of the integer subspace statement in [Subspace](OddZeta/Subspace.lean) are adapted to this project's notation and interfaces from [OpenAI, math, revision 0a7d702ba75d](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean). The [upstream license](LICENSE-OpenAI-math.txt) accompanies that material.
