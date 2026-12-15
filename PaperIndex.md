# Guide to the Lean statements

This index follows the numbering of the second version of *An Alternative Proof of the Transcendence of Odd Zeta Values and Rational Approximations by Polynomial Division* (English source SHA-256 `12a2578f75fe83aa00ab0b53d156f19fb3bce1a808781e295203666c67deccb2`). Each name has the common prefix `OddZeta.`. The links point to the declarations in release 0.3.1. Some rows refer to definitions that specify the quantifiers or the executable function.

The premises column uses the [notation of Appendix B](README.md#mathematical-premises). A dash means the row does not invoke G, C or W. Local assumptions such as injectivity of a list of indices, the finite-type inequality or a bound on the volume still apply. A row with several declarations records the inputs needed for their combined conclusion. The Lean signatures give the exact hypotheses for each step. [Audit.lean](Audit.lean) checks all imported project declarations and displays selected statements separately.

**Where to start.** Compare the cost set and its two infima in the first row with the two witnesses in the opening example. Theorem 3.1 supplies the independence needed for mixed labels. Theorem 6.5 treats all delays in the lower bound. Sections 7 and 8 give the count from which §9 selects rows. The Appendix A search concerns small errors after multiplication by a reduced denominator, a separate question.

**Notation in the second version.** The integral group in §3.4 is $\mathcal M_s$ and the element with cyclotomic character $3$ in §3.6 is $g_0$. The product of the primes of $S$ is $\Pi_S$ in §8. The largest grid parameter in §9.1 is $B_{\max}$, with default value 2. Appendix A writes $\mathcal T_{N,n}=\binom{N+n}{n}$ and $\mathcal T_{n,n}=\binom{2n}{n}$. The change of notation leaves the Lean declarations unchanged.

**Conventions.** The index is `k = s − 3`, so `k = 0` is the third zeta value. For an arbitrary polynomial integral the index is `d = s − 1`. The first entry in a principal-part array corresponds to a simple pole. The arguments in `Kernel.J k u n` and `Kernel.R k u n` are the shifted order, starting index and row. The original signed phase is `Kernel.gridPhase k 0 n`. In the ray modules the base is `B = A + 1`. In the graph the vertex `none` represents the common denominator and `some i` represents coordinate $i$.


## 1.1 and the introduction

For (1.3), take $I=\{0\}$ in the [definition of the error set](OddZeta/RaysOpeningReal.lean#L42). The [two bounds on its infimum](OddZeta/RaysOpeningReal.lean#L47) and the [proof that the minimum is attained](OddZeta/RaysOpeningReal.lean#L85) use (G) and (C). Allowing every nonnegative delay gives the variant following (1.3). The single error in Theorem 4.5(ii) uses only (C).

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Theorem 1.1 | G, C | Mixed family on real blocks. One zero-delay row realizes both estimates to within powers $X^{\pm\epsilon}$ and meets the height conditions. On integer blocks the theorem specifies a rational selector. | [`Asym.Ray.simultaneous`](OddZeta/RaysMain.lean#L110)<br>[`Asym.Ray.RealInfima`](OddZeta/RaysMain.lean#L45)<br>[`Asym.Ray.realCosts`](OddZeta/RaysMain.lean#L37)<br>[`Asym.Ray.Label`](OddZeta/RaysIndependence.lean#L125) |
| Theorem 1.1 | C | Distinct polynomial orders at one arbitrary integer base $B\ge2$, including composite bases. | [`Asym.Ray.simultaneous_fixed`](OddZeta/RaysMain.lean#L124) |
| §9.1 | G, C | The finite algorithm for the mixed family. The executable trial values agree with the inputs in the existence theorem. | [`Asym.Ray.Executable.mixed`](OddZeta/RaysExecutable.lean#L101)<br>[`Asym.Ray.Executable.choose`](OddZeta/RaysExecutable.lean#L87)<br>[`Asym.Ray.Executable.choose_eq`](OddZeta/RaysExecutable.lean#L94)<br>[`Asym.Ray.Executable.values_eq`](OddZeta/RaysExecutable.lean#L69)<br>[`Asym.Ray.Executable.gridTrial`](OddZeta/RaysExecutable.lean#L37) |
| §9.1 | C | The specialization of the algorithm to a single base. | [`Asym.Ray.Executable.fixed`](OddZeta/RaysExecutable.lean#L112) |
| Opening pair | — | The executable choice in the opening example. The cleared-error estimate and the simultaneous height below are existential on real blocks. | [`Asym.Ray.Executable.opening`](OddZeta/RaysExecutable.lean#L122)<br>[`Asym.Ray.Executable.opening_eq`](OddZeta/RaysExecutable.lean#L128) |
| Opening pair | G, C | Bounds for the two errors, the reduced denominator and the cleared error at the same index. | [`Asym.Ray.cleared_real`](OddZeta/RaysClearedReal.lean#L81) |

## 2. Polynomial division and the kernel

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| §2.1 | — | Fixed coefficient and division with the entire remainder retained. | [`fixed_quotient`](OddZeta/PolynomialDivision.lean#L69)<br>[`finite_division`](OddZeta/PolynomialDivision.lean#L80)<br>[`Kernel.Den.origin_finite`](OddZeta/PolynomialDivision.lean#L278) |
| §2.1 | — | Integral and quotient formulas for arbitrary polynomial inputs. | [`Kernel.Den.arbitrary_integral`](OddZeta/Integrals.lean#L764)<br>[`Kernel.Den.arbitrary_quotient`](OddZeta/Integrals.lean#L790) |
| Lemma 2.1 | — | Algebraic certificate, telescoping and the values at one. | [`Kernel.certificate`](OddZeta/Fractions.lean#L158)<br>[`Kernel.telescope`](OddZeta/Fractions.lean#L210)<br>[`Kernel.endpoint`](OddZeta/Fractions.lean#L1109) |
| Proposition 2.2 | — | Finite rational expression, evaluated quotient and the identity $J=Z(\zeta-R)$. | [`Kernel.R_finite`](OddZeta/Fractions.lean#L631)<br>[`Kernel.quotient_actual`](OddZeta/Fractions.lean#L1207)<br>[`Kernel.rectangle`](OddZeta/Fractions.lean#L704) |
| Proposition 2.2 | — | Integral representations, simplex and positivity estimates. | [`Kernel.two_integrals`](OddZeta/Integrals.lean#L288)<br>[`Kernel.Forward.lapK_simplex`](OddZeta/KernelBounds.lean#L736)<br>[`Kernel.Inverse.pointwise`](OddZeta/KernelBounds.lean#L211)<br>[`Kernel.Inverse.lapL_pos`](OddZeta/KernelBounds.lean#L229) |
| Example 2.3 | — | The first integral and the second rational approximant at order seven. | [`Kernel.Den.J_one`](OddZeta/Arithmetic.lean#L852)<br>[`Kernel.Den.R_two`](OddZeta/Arithmetic.lean#L820) |
| Proposition 2.4 | — | Differences in the starting index and in the order. The finite truncation includes $k=0$. | [`Kernel.Den.step_start`](OddZeta/Arithmetic.lean#L698)<br>[`Kernel.Den.step_order`](OddZeta/Arithmetic.lean#L712)<br>[`Kernel.Den.truncation`](OddZeta/Arithmetic.lean#L752) |
| Proposition 2.5 | — | Uniform decay including $s=3$, and the optimal ratio. | [`Kernel.Entropy.uniform`](OddZeta/CoefficientBounds.lean#L447)<br>[`Kernel.Entropy.optimal_iff`](OddZeta/CoefficientBounds.lean#L720)<br>[`Kernel.Entropy.best_limit`](OddZeta/CoefficientBounds.lean#L770) |
| Lemma 2.6 | — | Clearing the rational term and the linear form. | [`Kernel.Den.clears`](OddZeta/Arithmetic.lean#L532)<br>[`Kernel.Den.clearing_factor`](OddZeta/Arithmetic.lean#L686) |

## 3. Joint algebraic independence

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| §3.4 | G | Data required for the integral comparison, before deducing nonsplitting. | [`IntegralExtension.Comparison`](OddZeta/IntegralRows.lean#L25)<br>[`IntegralExtension.Input`](OddZeta/IntegralRows.lean#L110) |
| §3.4 | — | Algebra in a finitely generated group. These lemmas assume the stated transfer and nonvanishing hypotheses in their types. | [`IntegralExtension.separated`](OddZeta/IntegralExtension.lean#L42)<br>[`IntegralExtension.nontorsion`](OddZeta/IntegralExtension.lean#L132) |
| §3.4 | G | The finite reductions rule out a splitting. Vanishing of the equivariant rows then supplies the earlier interface. | [`IntegralExtension.Comparison.nonsplit`](OddZeta/IntegralRows.lean#L70)<br>[`IntegralExtension.Comparison.zero_row`](OddZeta/IntegralRows.lean#L84)<br>[`IntegralExtension.Input.rows`](OddZeta/IntegralRows.lean#L130) |
| Lemma 3.2 | — | Rank for the full cyclotomic kernel and its intersection with a finite-index subgroup, including the prime $2$. | [`PrimeLogs.prime_rank`](OddZeta/Realizations.lean#L301)<br>[`PrimeLogs.prime_rank_restricted`](OddZeta/Realizations.lean#L327) |
| §§3.6–3.8 | — | Equivalence of the two tests. This equivalence alone does not establish either test. | [`RowTheory.dual_iff`](OddZeta/Realizations.lean#L626) |
| §§3.6–3.8 | Fixed-line test | One-column argument for a regular triangular action with the specified rows. | [`Triangular.one_column`](OddZeta/BettiRows.lean#L692) |
| Theorem 3.1 | G | The revised route with the integral comparison. The first declaration uses $2\pi i$, the second $\pi$. The third gives the separate two-dimensional proof for $\zeta(7)$. | [`IntegralExtension.Input.complex_dual`](OddZeta/IntegralRows.lean#L145)<br>[`IntegralExtension.Input.joint_dual`](OddZeta/IntegralRows.lean#L150)<br>[`IntegralExtension.Input.seventh_dual`](OddZeta/IntegralRows.lean#L155) |
| Theorem 3.1 | G | Intermediate interface for the same row argument, filled by the preceding comparison. Both action conventions are available. | [`PrimeLogs.GeometricInput.complex_dual`](OddZeta/Realizations.lean#L634)<br>[`PrimeLogs.GeometricInput.joint_dual`](OddZeta/Realizations.lean#L639)<br>[`PrimeLogs.GeometricInput.seventh_dual`](OddZeta/Realizations.lean#L644)<br>[`PrimeLogs.GeometricInput.joint`](OddZeta/Realizations.lean#L445)<br>[`PrimeLogs.GeometricInput.seventh`](OddZeta/Realizations.lean#L456) |
| Corollary 3.3 | G | Transfer to the kernel errors, including a fixed error of order seven. | [`Kernel.joint_errors`](OddZeta/Fractions.lean#L731)<br>[`Kernel.seven_errors`](OddZeta/Fractions.lean#L756) |

## 4. Phases on the polynomial grids

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Proposition 4.1 | — | Diagonal expansion, coefficients and transcendence of $\log 2$. | [`Asym.diagonal_expansion`](OddZeta/JointEstimates.lean#L409)<br>[`Asym.coefficients_log`](OddZeta/JointEstimates.lean#L392)<br>[`LogTwo.transcendental`](OddZeta/LogTwo.lean#L405) |
| Corollary 4.2 | — | Uniform distribution on a progression, including the underlying moment argument. | [`Asym.unconditional_distribution`](OddZeta/JointEstimates.lean#L477)<br>[`Asym.Moments.uniform`](OddZeta/Equidistribution.lean#L799) |
| Proposition 4.3 | — | Expansion on an arbitrary ray, with the degree and evaluation of the delay terms and a nonvanishing inverse-linear coefficient. | [`Asym.Ray.ray_phase`](OddZeta/RaysFamily.lean#L122)<br>[`Asym.Ray.delay_degrees`](OddZeta/RaysCoefficients.lean#L520)<br>[`Asym.Ray.delay_eval`](OddZeta/RaysCoefficients.lean#L535)<br>[`Asym.Ray.rho_ne`](OddZeta/RaysCoefficients.lean#L454)<br>[`Asym.Ray.actual`](OddZeta/RaysTail.lean#L118) |
| Corollary 4.4 | — | Transcendence of a single slope and independence at one base. | [`Asym.Ray.slope_transcendental`](OddZeta/RaysJet.lean#L57)<br>[`Asym.Ray.single_base`](OddZeta/RaysJet.lean#L124) |
| Corollary 4.4 | G | Rational linear independence with $1$ for the mixed labels. | [`Asym.Ray.joint_slopes`](OddZeta/RaysIndependence.lean#L194) |
| Theorem 4.5(i) | — | Two-sided selection at order seven and the distribution of the rational predictor. | [`Asym.seventh_unconditional`](OddZeta/JointEstimates.lean#L419)<br>[`Asym.predictor_uniform`](OddZeta/JointEstimates.lean#L446) |
| §4 | — | Exact least distance for a fixed row of the original grid. | [`Asym.grid_best`](OddZeta/JointEstimates.lean#L52) |
| Theorem 4.5(ii) | C | Sharp exponent for the order-seven approximation. | [`Asym.seventh_conditional`](OddZeta/JointEstimates.lean#L437) |

## 5. Reduced denominators

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Theorem 5.1 | — | Grid valuation, primorial divisibility, denominator product, density one and the uncorrected pair. | [`Kernel.Den.grid_valuation`](OddZeta/Congruences.lean#L672)<br>[`Kernel.Den.primorial_divisibility`](OddZeta/Congruences.lean#L528)<br>[`Kernel.Den.adjacent_rows`](OddZeta/Congruences.lean#L642)<br>[`Approx.density_one`](OddZeta/Quadratic.lean#L957)<br>[`Kernel.Den.primitive_uncorrected`](OddZeta/Gap.lean#L513) |
| Theorem 5.1 | C | Every pair of corrections on all sufficiently large rows. | [`Approx.every_correction`](OddZeta/Quadratic.lean#L965) |
| Lemmas 5.2–5.3 | — | Row valuations, stability under correction, the full no-carry interval and positivity on the smaller row. | [`Kernel.Den.row_valuations`](OddZeta/Congruences.lean#L714)<br>[`Kernel.Den.corrected_valuations`](OddZeta/Congruences.lean#L730)<br>[`Kernel.Den.full_window`](OddZeta/Congruences.lean#L359)<br>[`Kernel.smaller_pos`](OddZeta/Integrals.lean#L725) |
| §5 | — | Translation of the grid phase and its expansion. | [`Kernel.Den.phase_step`](OddZeta/Gap.lean#L425)<br>[`Kernel.Den.translated_expansion`](OddZeta/Gap.lean#L486) |
| Theorem 5.4 | — | Comparison of two carry rows, local mass, and the uniform tail on real intervals. | [`SingleRow.two_carry`](OddZeta/SingleRowTwoCarry.lean#L88)<br>[`SingleRow.fixed_mass`](OddZeta/SingleRowFixedMass.lean#L42)<br>[`SingleRow.individual_rows_real`](OddZeta/SingleRowReal.lean#L69) |
| Theorem 5.4 | — | Fixed-delay cost and the global bound obtained by summing over dyadic intervals. | [`SingleRow.single_cost_real`](OddZeta/SingleRowReal.lean#L88)<br>[`SingleRow.cost_global_real`](OddZeta/SingleRowRealGlobal.lean#L90) |
| Corollary 5.5 | — | Three consecutive orders. Positivity of the displayed exponent depends on the order. | [`SingleRow.three_consecutive`](OddZeta/SingleRowTriple.lean#L53) |
| Proposition 5.6 | — | Carry residue, criterion for its vanishing under the unit condition, and a simultaneous version. | [`SingleRow.carry_residue`](OddZeta/SingleRowCarry.lean#L79)<br>[`SingleRow.carry_zero_iff`](OddZeta/SingleRowVanish.lean#L49)<br>[`SingleRow.carry_simultaneous`](OddZeta/SingleRowSimultaneous.lean#L52) |
| Proposition 5.6 | — | Mean, tail and local diagonal estimates. The moving-start mean has its own order hypothesis. | [`SingleRow.diagonal_mean_real`](OddZeta/SingleRowRealMean.lean#L26)<br>[`SingleRow.diagonal_tail_real`](OddZeta/SingleRowRealMean.lean#L78)<br>[`SingleRow.diagonal_local_real`](OddZeta/SingleRowRealLocal.lean#L45)<br>[`SingleRow.moving_mean`](OddZeta/SingleRowMovingMean.lean#L53) |
| §§5 and 9.1 | — | Uniform column asymptotics and exclusions for logarithmically many delays. | [`SingleRow.column_uniform`](OddZeta/SingleRowColumnLimit.lean#L62)<br>[`SingleRow.all_delays_real`](OddZeta/SingleRowAllDelays.lean#L74) |

## 6. Product bounds

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| §6 | Integer subspace theorem | Reduction from arbitrary nondegenerate local forms to the coordinate forms used below. | [`Curve.IntegerSubspace.toCoordinate`](OddZeta/Subspace.lean#L84) |
| Proposition 6.1 | — | Ordinary loop formula, field membership and the seventh value. | [`Curve.curve_formula`](OddZeta/Prescribed.lean#L681)<br>[`Curve.zeta_mem`](OddZeta/CurvePeriods.lean#L859)<br>[`Curve.loop_seven`](OddZeta/Prescribed.lean#L711) |
| Lemma 6.2 | C | Lower bound for the distance to the integers, given the expansion and transcendental slope. | [`Approx.quadratic`](OddZeta/Quadratic.lean#L426) |
| Proposition 6.3 | C | Product bound including the finite-place factors. Related specializations handle an empty set of primes and shifted phases. | [`Approx.local_product_lower`](OddZeta/LocalProduct.lean#L79)<br>[`Approx.product`](OddZeta/Quadratic.lean#L816)<br>[`Approx.shifted_product`](OddZeta/Quadratic.lean#L977) |
| Corollary 6.4 | C | Rounding the rational approximation. | [`Approx.rounding`](OddZeta/Quadratic.lean#L971) |
| Theorem 6.5 | C | All delays and nonzero signed corrections at one polynomial base. | [`Asym.Ray.uniform_fixed`](OddZeta/RaysFamily.lean#L47) |
| Theorem 6.5 | G, C | All delays and nonzero signed corrections in the full family. | [`Asym.Ray.uniform_starts`](OddZeta/RaysExtrema.lean#L108) |

## 7. Local counting and extrema

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Theorem 7.1 | C | Scaled boxes, congruence conditions and exact prime powers. | [`Asym.scaled_discrepancy`](OddZeta/ScaledCounting.lean#L65)<br>[`Asym.residue_discrepancy`](OddZeta/ScaledCounting.lean#L108)<br>[`Asym.exact_discrepancy`](OddZeta/ScaledCounting.lean#L115) |
| Theorem 7.1 | C | The two extrema and the original grid specialization. | [`Asym.local_estimates`](OddZeta/LocalApplications.lean#L139)<br>[`Asym.grid_local_estimates`](OddZeta/LocalApplications.lean#L152) |
| Lemma 7.2 | C | Scaled dual estimate and its unscaled version. | [`Asym.scaled_dual`](OddZeta/ScaledDual.lean#L370)<br>[`Asym.dual`](OddZeta/Dual.lean#L466) |
| §7 | — | Weighted reciprocal sum with a spacing hypothesis. | [`Asym.weighted_reciprocal_power`](OddZeta/WeightedModes.lean#L142) |
| Theorem 7.3 | C | Discrepancy and joint estimates, with a fixed set of primes on real blocks. | [`Asym.discrepancy`](OddZeta/Counting.lean#L1093)<br>[`Asym.joint_distribution`](OddZeta/JointEstimates.lean#L486) |
| Corollary 7.4 | C | Rational selection with a prescribed parity. | [`Asym.selection_hits`](OddZeta/JointEstimates.lean#L452) |

## 8. Reduced fractions and graph conditions

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Theorem 8.1 | C | Counting and best approximation with prescribed parts. The two entries use the coordinate and integer versions of the subspace input. | [`Curve.CoordinateSubspace.prescribed`](OddZeta/Prescribed.lean#L571)<br>[`Curve.IntegerSubspace.prescribed`](OddZeta/Prescribed.lean#L577) |
| Theorem 8.1 | Ridout | Variant under the weaker strip bound and its equivalence with the primitive formulation. | [`Curve.RidoutStrip.prescribed`](OddZeta/Prescribed.lean#L555)<br>[`Curve.ridout_iff_primitive`](OddZeta/Subspace.lean#L452) |
| Theorem 8.2 | C | A primitive vector of numerators and denominator. This imposes one gcd on the whole vector. | [`Asym.Primitive.count`](OddZeta/PrimitiveVector.lean#L39)<br>[`Asym.Primitive.minima`](OddZeta/PrimitiveMinima.lean#L112) |
| Theorem 8.3 | C | Fixed $S$. The graph gives pairwise gcd restrictions on selected edges. There are separate minima for phases and linear coordinates. | [`GraphSieve.fixed_real`](OddZeta/GraphSieveReal.lean#L120)<br>[`GraphSieve.phase_minima`](OddZeta/GraphSieveMinima.lean#L100)<br>[`GraphSieve.linear_minima`](OddZeta/GraphSieveMinima.lean#L110) |
| Theorem 8.3, (8.10) | — | Variable $S$. The finite-type inequality, the affine error bound and the loop-free graph are explicit hypotheses. The proof uses finite group averaging for the sieve. | [`GraphSieve.TypedCount`](OddZeta/RaysFiniteCount.lean#L39)<br>[`GraphSieve.FiniteType.count`](OddZeta/RaysFiniteCount.lean#L55)<br>[`GraphSieve.Units.sieved`](OddZeta/UnitSieve.lean#L97)<br>[`GraphSieve.TypedCount.relative`](OddZeta/RaysRelative.lean#L64) |
| Theorem 8.3, grids | W | The measure at $\log 2$ supplies the finite-type hypothesis for distinct orders on the original grids. | [`Asym.LogTwoMeasure`](OddZeta/RaysMeasure.lean#L30)<br>[`GraphSieve.grid_typed_orders`](OddZeta/RaysTypedGrid.lean#L95) |

## 9. Applications

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Corollary 9.1 | G, C | The irrationality exponent and prescribed parts for $\zeta(7)$ and every fixed error of order seven. The first entry uses the revised integral data. | [`Asym.Ray.fixed_errors`](OddZeta/RaysExecutable.lean#L140)<br>[`Curve.CoordinateSubspace.seven_corollary`](OddZeta/Prescribed.lean#L616)<br>[`Curve.IntegerSubspace.seven_corollary`](OddZeta/Prescribed.lean#L627)<br>[`Curve.CoordinateSubspace.seven_errors`](OddZeta/Subspace.lean#L779) |
| Corollary 9.1 | C and irrationality | Alternative starting with irrationality of $\zeta(7)$ as a hypothesis. | [`Curve.CoordinateSubspace.seven_from_irrational`](OddZeta/Prescribed.lean#L599)<br>[`Curve.CoordinateSubspace.seven_of_irrational`](OddZeta/Subspace.lean#L758) |
| Corollary 9.2 | G, C | Simultaneous estimates for the two coordinates of order seven. | [`Asym.Ray.seventh_estimates`](OddZeta/RaysExecutable.lean#L151)<br>[`Asym.together_local_estimates`](OddZeta/LocalApplications.lean#L163)<br>[`Curve.CoordinateSubspace.mixed_corollary`](OddZeta/Mixed.lean#L200)<br>[`Curve.IntegerSubspace.mixed_corollary`](OddZeta/Mixed.lean#L206) |
| Corollary 9.3 | G, C | Individual exponents and common-denominator minima. The star graph enforces lowest terms for each fraction when the prescriptions allow it. | [`Asym.Primitive.periods`](OddZeta/SharedDenominator.lean#L100)<br>[`Curve.CoordinateSubspace.joint_exponent`](OddZeta/Subspace.lean#L773) |
| Corollary 9.3 | C and independence | Version starting with the independence of the period family. | [`Asym.Primitive.for_periods`](OddZeta/SharedDenominator.lean#L93) |

## Appendix A. Candidate search

| Place | Premises | What to check | Declarations |
| --- | --- | --- | --- |
| Theorem A.1 | — | Local prime information, range exclusions, short clearing and the recovery ratio. | [`Search.horizontal_local`](OddZeta/SearchPrimeLocal.lean#L42)<br>[`Search.height_ranges`](OddZeta/SearchPrimeStrict.lean#L48)<br>[`Search.clearing_short`](OddZeta/SearchPrimeClearing.lean#L57)<br>[`Search.recovery_ratio`](OddZeta/SearchPrimeLocal.lean#L117) |
| Theorem A.1 | — | Phase approximation and the alternative between the denominator and phase tests for all sufficiently large orders. | [`Search.Phase.approx_error`](OddZeta/PhaseSignal.lean#L75)<br>[`Search.Phase.cover`](OddZeta/PhaseMargin.lean#L55) |
| Theorem A.1 | W | Sparse phase occurrences, uniqueness at a fixed large order and logarithmic output for the phase part. | [`Search.Phase.no_five`](OddZeta/PhaseConic.lean#L30)<br>[`Search.Phase.unique`](OddZeta/PhaseUnique.lean#L101)<br>[`Search.Phase.through_card`](OddZeta/PhaseEnumeration.lean#L81) |
| Theorem A.1 | — | Enumeration of the rational test, width of the signal and the phase work sum. | [`Search.Phase.through_spec`](OddZeta/PhaseEnumeration.lean#L66)<br>[`Search.Phase.Bisect.dyadic_bits`](OddZeta/PhaseBisect.lean#L41)<br>[`Search.Phase.range_cost`](OddZeta/PhaseWork.lean#L82) |
| Theorem A.1 | — | Recovery from bounded residues and identification of the two quotient digits under the stated arithmetic conditions. | [`Recovery.small_vector`](OddZeta/Recovery.lean#L113)<br>[`Recovery.unique_small_correction`](OddZeta/Recovery.lean#L151)<br>[`BlockDigits.weighted`](OddZeta/BlockDigits.lean#L25)<br>[`BlockDigits.two_digits`](OddZeta/BlockDigits.lean#L50) |
| Theorem A.1 | — | Abstract monotone inversion under the specified tail identities and signs. | [`RowInverse.Tails.support`](OddZeta/RowInverse.lean#L98)<br>[`RowInverse.Tails.injective`](OddZeta/RowInverse.lean#L120)<br>[`RowInverse.Tails.decision`](OddZeta/RowInverse.lean#L139) |
| Theorem A.1 | — | Exact denominator test on sufficiently late blocks and spacing of the denominator candidates. | [`Search.denominator_spec`](OddZeta/SearchList.lean#L36)<br>[`Search.denominator_spacing`](OddZeta/SearchTheorem.lean#L28) |
| Theorem A.1 | — | Coverage for sufficiently large orders. The balanced and reference batches agree for every terminal bound. | [`Search.answers_complete`](OddZeta/SearchAnswers.lean#L102)<br>[`Search.Split.batch_eq`](OddZeta/SearchMatrixBatch.lean#L92)<br>[`Search.Split.answers_complete`](OddZeta/SearchMatrixBatch.lean#L111) |
| Theorem A.1 | W | Full list guarantees for each implementation. These are supersets of the solutions. A returned candidate need not satisfy the cost cutoff. | [`Search.bounded_list`](OddZeta/SearchTheorem.lean#L55)<br>[`Search.Split.bounded_list`](OddZeta/SearchMatrixBatch.lean#L130) |
| Theorem A.1, cost | Model | Width and query estimates and a sum in a cost model. The last declaration assumes a price bound for fast arithmetic. The complete bit analysis remains a paper proof. | [`Search.Split.cut_input_bound`](OddZeta/SearchMatrixWidths.lean#L79)<br>[`Search.Queries.clipped_dyadic`](OddZeta/SearchDyadic.lean#L74)<br>[`Search.Work.total_bound`](OddZeta/SearchCost.lean#L149) |

## Limits of the correspondence

* A proof can reach the same estimate by a different argument. In (8.10) compare the quantifier order in [`GraphSieve.TypedCount`](OddZeta/RaysFiniteCount.lean#L39) with the paper. One constant and one threshold work for every eligible finite set of primes after the block is chosen. The finite-group averaging argument does not verify every tiling step printed in §8.3.
* The search returns a finite **set of candidates**. Coverage is asserted for all sufficiently large orders. The bound of two applies at each fixed starting index. Only the denominator branch has the stated separation estimate. The logarithmic count concerns the entire returned set.
* The cost model and the inequalities for its components do not certify the running time of a compiled program. The proof of the full bit bound, the geometric construction of the inputs to §3, the external subspace theorem and the source of the fixed-degree transcendence measure remain outside this Lean package.
