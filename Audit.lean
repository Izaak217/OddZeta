import OddZeta
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Audit of the OddZeta exports, v0.3.1

Load full proof bodies and check the constants of the project modules. Print the
types of selected endpoints, so that geometric and arithmetic hypotheses
remain visible alongside the logical axiom reports.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    if (`OddZeta).isPrefixOf m && m != `OddZeta then
      let some id := env.getModuleIdx? m | throwError "Cannot locate {m}"
      count := count + 1
      let names := env.header.moduleData[id]!.constNames
      if names.isEmpty then throwError "Empty module {m}"
      for name in names do
        let some info := env.find? name | throwError "Cannot read {name}"
        if info.isUnsafe then throwError "Unsafe declaration {name}"
        if let .axiomInfo _ := info then throwError "Project axiom {name}"
        if let .thmInfo _ := info then thms := thms + 1
        total := total + 1
        for ax in ← collectAxioms name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {name}"
          used := used.insert ax
  if count != 430 || thms == 0 then throwError "Only {count} modules and {thms} theorems found"
  logInfo m!"Axiom audit passed for {count} modules and {total} imported constants, including {thms} theorem entries. Union of axioms: {used.toList}."

/- Representative statements, including the hypotheses left as arguments. -/
#check OddZeta.Asym.seventh_unconditional
#check OddZeta.Asym.seventh_conditional
#check OddZeta.Asym.joint_distribution
#check OddZeta.Curve.CoordinateSubspace.prescribed
#check OddZeta.Kernel.rectangle
#check OddZeta.PrimeLogs.prime_rank
#check OddZeta.PrimeLogs.GeometricInput.joint_dual
#check OddZeta.PrimeLogs.GeometricInput.seventh_dual
#check OddZeta.Kernel.joint_errors
#check OddZeta.Kernel.Den.adjacent_rows
#check OddZeta.Approx.density_one
#check OddZeta.Approx.every_correction
#check OddZeta.Approx.shifted_product
#check OddZeta.Approx.rounding
#check OddZeta.Asym.selection_hits
#check OddZeta.Curve.curve_formula
#check OddZeta.Curve.CoordinateSubspace.seven_from_irrational
#check OddZeta.Curve.CoordinateSubspace.seven_corollary
#check OddZeta.Curve.CoordinateSubspace.mixed_corollary

/- Individual axiom reports for the paper-to-Lean index. -/
#print axioms OddZeta.fixed_quotient
#print axioms OddZeta.finite_division
#print axioms OddZeta.Kernel.Den.origin_finite
#print axioms OddZeta.Kernel.Den.arbitrary_integral
#print axioms OddZeta.Kernel.Den.arbitrary_quotient
#print axioms OddZeta.Kernel.certificate
#print axioms OddZeta.Kernel.telescope
#print axioms OddZeta.Kernel.endpoint
#print axioms OddZeta.Kernel.R_finite
#print axioms OddZeta.Kernel.quotient_actual
#print axioms OddZeta.Kernel.two_integrals
#print axioms OddZeta.Kernel.Forward.lapK_simplex
#print axioms OddZeta.Kernel.Inverse.pointwise
#print axioms OddZeta.Kernel.Inverse.lapL_pos
#print axioms OddZeta.Kernel.Den.J_one
#print axioms OddZeta.Kernel.Den.R_two
#print axioms OddZeta.Kernel.Den.step_start
#print axioms OddZeta.Kernel.Den.step_order
#print axioms OddZeta.Kernel.Den.truncation
#print axioms OddZeta.Kernel.Den.clearing_factor
#print axioms OddZeta.Asym.Moments.uniform
#print axioms OddZeta.Kernel.Entropy.uniform
#print axioms OddZeta.Kernel.Entropy.optimal_iff
#print axioms OddZeta.Kernel.Entropy.best_limit
#print axioms OddZeta.PrimeLogs.prime_rank
#print axioms OddZeta.PrimeLogs.prime_rank_restricted
#print axioms OddZeta.RowTheory.dual_iff
#print axioms OddZeta.PrimeLogs.GeometricInput.complex_dual
#print axioms OddZeta.PrimeLogs.GeometricInput.joint_dual
#print axioms OddZeta.PrimeLogs.GeometricInput.seventh_dual
#print axioms OddZeta.Triangular.one_column
#print axioms OddZeta.Kernel.seven_errors
#print axioms OddZeta.Curve.CoordinateSubspace.seven_errors
#print axioms OddZeta.Kernel.joint_errors
#print axioms OddZeta.LogTwo.transcendental
#print axioms OddZeta.Asym.coefficients_log
#print axioms OddZeta.Asym.diagonal_expansion
#print axioms OddZeta.Asym.seventh_unconditional
#print axioms OddZeta.Asym.seventh_conditional
#print axioms OddZeta.Asym.predictor_uniform
#print axioms OddZeta.Asym.selection_hits
#print axioms OddZeta.Asym.unconditional_distribution
#print axioms OddZeta.Asym.joint_distribution
#print axioms OddZeta.Kernel.Den.full_window
#print axioms OddZeta.Kernel.smaller_pos
#print axioms OddZeta.Kernel.Den.grid_valuation
#print axioms OddZeta.Kernel.Den.row_valuations
#print axioms OddZeta.Kernel.Den.corrected_valuations
#print axioms OddZeta.Kernel.Den.primorial_divisibility
#print axioms OddZeta.Kernel.Den.adjacent_rows
#print axioms OddZeta.Kernel.Den.phase_step
#print axioms OddZeta.Kernel.Den.translated_expansion
#print axioms OddZeta.Approx.density_one
#print axioms OddZeta.Kernel.Den.primitive_uncorrected
#print axioms OddZeta.Approx.every_correction
#print axioms OddZeta.Approx.quadratic
#print axioms OddZeta.Approx.shifted_product
#print axioms OddZeta.Approx.rounding
#print axioms OddZeta.Asym.dual
#print axioms OddZeta.Asym.discrepancy
#print axioms OddZeta.Curve.ridout_iff_primitive
#print axioms OddZeta.Curve.RidoutStrip.prescribed
#print axioms OddZeta.Curve.CoordinateSubspace.prescribed
#print axioms OddZeta.Curve.IntegerSubspace.prescribed
#print axioms OddZeta.Curve.curve_formula
#print axioms OddZeta.Curve.zeta_mem
#print axioms OddZeta.Curve.loop_seven
#print axioms OddZeta.Curve.CoordinateSubspace.seven_from_irrational
#print axioms OddZeta.Curve.CoordinateSubspace.seven_corollary
#print axioms OddZeta.Curve.IntegerSubspace.seven_corollary
#print axioms OddZeta.Curve.CoordinateSubspace.mixed_corollary
#print axioms OddZeta.Curve.IntegerSubspace.mixed_corollary
#print axioms OddZeta.Approx.product
#print axioms OddZeta.Curve.CoordinateSubspace.seven_of_irrational
#print axioms OddZeta.Kernel.rectangle
#print axioms OddZeta.PrimeLogs.GeometricInput.joint
#print axioms OddZeta.PrimeLogs.GeometricInput.seventh
#print axioms OddZeta.Curve.CoordinateSubspace.joint_exponent
#print axioms OddZeta.Asym.grid_best

/- Supported congruences, exact S-parts and their minima on dyadic blocks. -/
#check OddZeta.Approx.local_product_lower
#print axioms OddZeta.Approx.local_product_lower
#check OddZeta.Asym.scaled_dual
#print axioms OddZeta.Asym.scaled_dual
#check OddZeta.Asym.weighted_reciprocal_power
#print axioms OddZeta.Asym.weighted_reciprocal_power
#check OddZeta.Asym.scaled_discrepancy
#print axioms OddZeta.Asym.scaled_discrepancy
#check OddZeta.Asym.residue_discrepancy
#print axioms OddZeta.Asym.residue_discrepancy
#check OddZeta.Asym.exact_discrepancy
#print axioms OddZeta.Asym.exact_discrepancy
#check OddZeta.Asym.local_estimates
#print axioms OddZeta.Asym.local_estimates
#check OddZeta.Asym.grid_local_estimates
#print axioms OddZeta.Asym.grid_local_estimates
#check OddZeta.Asym.together_local_estimates
#print axioms OddZeta.Asym.together_local_estimates
#check OddZeta.Recovery.small_vector
#print axioms OddZeta.Recovery.small_vector
#check OddZeta.Recovery.unique_small_correction
#print axioms OddZeta.Recovery.unique_small_correction
#check OddZeta.BlockDigits.weighted
#print axioms OddZeta.BlockDigits.weighted
#check OddZeta.BlockDigits.two_digits
#print axioms OddZeta.BlockDigits.two_digits
#check OddZeta.RowInverse.Tails.support
#print axioms OddZeta.RowInverse.Tails.support
#check OddZeta.RowInverse.Tails.injective
#print axioms OddZeta.RowInverse.Tails.injective
#check OddZeta.RowInverse.Tails.decision
#print axioms OddZeta.RowInverse.Tails.decision

/- Integral extension, simultaneous selection, graph and search endpoints. -/
#check OddZeta.IntegralExtension.separated
#print axioms OddZeta.IntegralExtension.separated
#check OddZeta.IntegralExtension.nontorsion
#print axioms OddZeta.IntegralExtension.nontorsion
#check OddZeta.IntegralExtension.Comparison.nonsplit
#print axioms OddZeta.IntegralExtension.Comparison.nonsplit
#check OddZeta.IntegralExtension.Comparison.zero_row
#print axioms OddZeta.IntegralExtension.Comparison.zero_row
#check OddZeta.IntegralExtension.Input.complex_dual
#print axioms OddZeta.IntegralExtension.Input.complex_dual
#check OddZeta.IntegralExtension.Input.joint_dual
#print axioms OddZeta.IntegralExtension.Input.joint_dual
#check OddZeta.IntegralExtension.Input.seventh_dual
#print axioms OddZeta.IntegralExtension.Input.seventh_dual
#check OddZeta.Asym.Ray.ray_phase
#print axioms OddZeta.Asym.Ray.ray_phase
#check OddZeta.Asym.Ray.rho_ne
#print axioms OddZeta.Asym.Ray.rho_ne
#check OddZeta.Asym.Ray.delay_degrees
#print axioms OddZeta.Asym.Ray.delay_degrees
#check OddZeta.Asym.Ray.delay_eval
#print axioms OddZeta.Asym.Ray.delay_eval
#check OddZeta.Asym.Ray.joint_slopes
#print axioms OddZeta.Asym.Ray.joint_slopes
#check OddZeta.Asym.Ray.uniform_fixed
#print axioms OddZeta.Asym.Ray.uniform_fixed
#check OddZeta.Asym.Ray.uniform_starts
#print axioms OddZeta.Asym.Ray.uniform_starts
#check OddZeta.SingleRow.two_carry
#print axioms OddZeta.SingleRow.two_carry
#check OddZeta.SingleRow.individual_rows_real
#print axioms OddZeta.SingleRow.individual_rows_real
#check OddZeta.SingleRow.single_cost_real
#print axioms OddZeta.SingleRow.single_cost_real
#check OddZeta.SingleRow.three_consecutive
#print axioms OddZeta.SingleRow.three_consecutive
#check OddZeta.SingleRow.cost_global_real
#print axioms OddZeta.SingleRow.cost_global_real
#check OddZeta.SingleRow.diagonal_mean_real
#print axioms OddZeta.SingleRow.diagonal_mean_real
#check OddZeta.SingleRow.diagonal_tail_real
#print axioms OddZeta.SingleRow.diagonal_tail_real
#check OddZeta.SingleRow.diagonal_local_real
#print axioms OddZeta.SingleRow.diagonal_local_real
#check OddZeta.SingleRow.moving_mean
#print axioms OddZeta.SingleRow.moving_mean
#check OddZeta.SingleRow.carry_simultaneous
#print axioms OddZeta.SingleRow.carry_simultaneous
#check OddZeta.SingleRow.fixed_mass
#print axioms OddZeta.SingleRow.fixed_mass
#check OddZeta.SingleRow.all_delays_real
#print axioms OddZeta.SingleRow.all_delays_real
#check OddZeta.GraphSieve.fixed_real
#print axioms OddZeta.GraphSieve.fixed_real
#check OddZeta.GraphSieve.phase_minima
#print axioms OddZeta.GraphSieve.phase_minima
#check OddZeta.GraphSieve.linear_minima
#print axioms OddZeta.GraphSieve.linear_minima
#check OddZeta.GraphSieve.Units.sieved
#print axioms OddZeta.GraphSieve.Units.sieved
#check OddZeta.GraphSieve.FiniteType.count
#print axioms OddZeta.GraphSieve.FiniteType.count
#check OddZeta.GraphSieve.TypedCount.relative
#print axioms OddZeta.GraphSieve.TypedCount.relative
#check OddZeta.GraphSieve.grid_typed_orders
#print axioms OddZeta.GraphSieve.grid_typed_orders
#check OddZeta.Asym.Primitive.count
#print axioms OddZeta.Asym.Primitive.count
#check OddZeta.Asym.Primitive.minima
#print axioms OddZeta.Asym.Primitive.minima
#check OddZeta.Asym.Primitive.for_periods
#print axioms OddZeta.Asym.Primitive.for_periods
#check OddZeta.Asym.Primitive.periods
#print axioms OddZeta.Asym.Primitive.periods
#check OddZeta.Asym.Ray.simultaneous
#print axioms OddZeta.Asym.Ray.simultaneous
#check OddZeta.Asym.Ray.simultaneous_fixed
#print axioms OddZeta.Asym.Ray.simultaneous_fixed
#check OddZeta.Asym.Ray.Executable.choose_eq
#print axioms OddZeta.Asym.Ray.Executable.choose_eq
#check OddZeta.Asym.Ray.Executable.fixed
#print axioms OddZeta.Asym.Ray.Executable.fixed
#check OddZeta.Asym.Ray.Executable.mixed
#print axioms OddZeta.Asym.Ray.Executable.mixed
#check OddZeta.Asym.Ray.cleared_real
#print axioms OddZeta.Asym.Ray.cleared_real
#check OddZeta.Search.horizontal_local
#print axioms OddZeta.Search.horizontal_local
#check OddZeta.Search.height_ranges
#print axioms OddZeta.Search.height_ranges
#check OddZeta.Search.clearing_short
#print axioms OddZeta.Search.clearing_short
#check OddZeta.Search.recovery_ratio
#print axioms OddZeta.Search.recovery_ratio
#check OddZeta.Search.Phase.approx_error
#print axioms OddZeta.Search.Phase.approx_error
#check OddZeta.Search.Phase.no_five
#print axioms OddZeta.Search.Phase.no_five
#check OddZeta.Search.Phase.unique
#print axioms OddZeta.Search.Phase.unique
#check OddZeta.Search.Phase.through_spec
#print axioms OddZeta.Search.Phase.through_spec
#check OddZeta.Search.Phase.through_card
#print axioms OddZeta.Search.Phase.through_card
#check OddZeta.Search.Phase.Bisect.dyadic_bits
#print axioms OddZeta.Search.Phase.Bisect.dyadic_bits
#check OddZeta.Search.Phase.range_cost
#print axioms OddZeta.Search.Phase.range_cost
#check OddZeta.Search.denominator_spec
#print axioms OddZeta.Search.denominator_spec
#check OddZeta.Search.denominator_spacing
#print axioms OddZeta.Search.denominator_spacing
#check OddZeta.Search.answers_complete
#print axioms OddZeta.Search.answers_complete
#check OddZeta.Search.bounded_list
#print axioms OddZeta.Search.bounded_list
#check OddZeta.Search.Split.batch_eq
#print axioms OddZeta.Search.Split.batch_eq
#check OddZeta.Search.Split.bounded_list
#print axioms OddZeta.Search.Split.bounded_list
#check OddZeta.Search.Split.cut_input_bound
#print axioms OddZeta.Search.Split.cut_input_bound
#check OddZeta.Search.Queries.clipped_dyadic
#print axioms OddZeta.Search.Queries.clipped_dyadic
#check OddZeta.Search.Work.total_bound
#print axioms OddZeta.Search.Work.total_bound
