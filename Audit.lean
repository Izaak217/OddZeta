import OddZeta
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Audit of the OddZeta exports, v3.0.9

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
        -- v3.0.1. Lean generates one runtime implementation for the constructor
        -- index of Binary.Tree. Check its safe specification and audit both.
        if info.isUnsafe then
          unless name == `OddZeta.V3.Binary.Tree.ctorIdx._impl do
            throwError "Unsafe declaration {name}"
          let some spec := env.find? `OddZeta.V3.Binary.Tree.ctorIdx
            | throwError "Missing safe constructor index"
          if spec.isUnsafe || spec.type != info.type then
            throwError "Constructor index specification mismatch"
          logInfo m!"Runtime helper {name} has safe specification {spec.name}."
        if let .axiomInfo _ := info then throwError "Project axiom {name}"
        if let .thmInfo _ := info then thms := thms + 1
        total := total + 1
        for ax in ← collectAxioms name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {name}"
          used := used.insert ax
  if count != 1697 || thms == 0 then throwError "Only {count} modules and {thms} theorems found"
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
#check OddZeta.V3.Binary.Paths.Selection.reach
#print axioms OddZeta.V3.Binary.Paths.Selection.reach
#check OddZeta.V3.TensorRow.move_nilpotent
#print axioms OddZeta.V3.TensorRow.move_nilpotent
#check OddZeta.V3.GammaWeight.Arguments.degree
#print axioms OddZeta.V3.GammaWeight.Arguments.degree
#check OddZeta.V3.IncompleteBeta.level_eq
#print axioms OddZeta.V3.IncompleteBeta.level_eq
#check OddZeta.V3.OrdinaryMix.WindowValues.Seven.selected
#print axioms OddZeta.V3.OrdinaryMix.WindowValues.Seven.selected
#check OddZeta.V3.Symplectic.Planes.joint
#print axioms OddZeta.V3.Symplectic.Planes.joint
#check OddZeta.V3.FermatDisk.coefficient_bound
#print axioms OddZeta.V3.FermatDisk.coefficient_bound
#check OddZeta.V3.Legendre.Forms.symmetry
#print axioms OddZeta.V3.Legendre.Forms.symmetry
#check OddZeta.V3.Legendre.Forms.complete_third
#print axioms OddZeta.V3.Legendre.Forms.complete_third
#check OddZeta.V3.Legendre.Third.relative_field
#print axioms OddZeta.V3.Legendre.Third.relative_field
#check OddZeta.V3.Legendre.Third.chosen_independent
#print axioms OddZeta.V3.Legendre.Third.chosen_independent
#check OddZeta.V3.Legendre.Third.relative_rank
#print axioms OddZeta.V3.Legendre.Third.relative_rank
#check OddZeta.V3.Legendre.Third.square_increment
#print axioms OddZeta.V3.Legendre.Third.square_increment
#check OddZeta.V3.Legendre.explicit_three_kinds
#print axioms OddZeta.V3.Legendre.explicit_three_kinds
#check OddZeta.V3.Legendre.arbitrary_bound
#print axioms OddZeta.V3.Legendre.arbitrary_bound

#check OddZeta.V3.Character.joint
#print axioms OddZeta.V3.Character.joint

#check OddZeta.V3.Lerch.Canonical.finite_degree
#print axioms OddZeta.V3.Lerch.Canonical.finite_degree

#check OddZeta.V3.Lerch.Canonical.finite_joint
#print axioms OddZeta.V3.Lerch.Canonical.finite_joint

#check OddZeta.V3.Lerch.Primitive.full_list
#print axioms OddZeta.V3.Lerch.Primitive.full_list

#check OddZeta.V3.Legendre.Third.Dependent.clearing_exists
#print axioms OddZeta.V3.Legendre.Third.Dependent.clearing_exists

#check OddZeta.V3.Legendre.Third.Dependent.Principal.differential
#print axioms OddZeta.V3.Legendre.Third.Dependent.Principal.differential

#check OddZeta.V3.Legendre.Third.Dependent.Principal.Closed.exact_twice
#print axioms OddZeta.V3.Legendre.Third.Dependent.Principal.Closed.exact_twice

#check OddZeta.V3.Legendre.Third.Dependent.Principal.Closed.symmetric
#print axioms OddZeta.V3.Legendre.Third.Dependent.Principal.Closed.symmetric

#check OddZeta.V3.Legendre.Third.Dependent.Differential.geometric_adjoined
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.geometric_adjoined

#check OddZeta.V3.Legendre.Third.Dependent.Complement.rank
#print axioms OddZeta.V3.Legendre.Third.Dependent.Complement.rank

#check OddZeta.V3.Legendre.Third.Dependent.Complement.full
#print axioms OddZeta.V3.Legendre.Third.Dependent.Complement.full

#check OddZeta.V3.Legendre.Third.Dependent.Differential.early_kernel
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.early_kernel

#check OddZeta.V3.Legendre.LogBridge.selected
#print axioms OddZeta.V3.Legendre.LogBridge.selected

#check OddZeta.V3.Legendre.LogBridge.full
#print axioms OddZeta.V3.Legendre.LogBridge.full

#check OddZeta.V3.Legendre.LogBridge.Tower.complement
#print axioms OddZeta.V3.Legendre.LogBridge.Tower.complement

#check OddZeta.V3.Legendre.LogBridge.formal_independent
#print axioms OddZeta.V3.Legendre.LogBridge.formal_independent

#check OddZeta.V3.Legendre.Forms.Quarter.third_tangent
#print axioms OddZeta.V3.Legendre.Forms.Quarter.third_tangent

#check OddZeta.V3.Legendre.Forms.Quarter.F_t
#print axioms OddZeta.V3.Legendre.Forms.Quarter.F_t

#check OddZeta.V3.Legendre.Forms.Quarter.G_t
#print axioms OddZeta.V3.Legendre.Forms.Quarter.G_t

#check OddZeta.V3.Legendre.Forms.Quarter.diagonal
#print axioms OddZeta.V3.Legendre.Forms.Quarter.diagonal

#check OddZeta.V3.Legendre.Forms.Quarter.log_third
#print axioms OddZeta.V3.Legendre.Forms.Quarter.log_third

#check OddZeta.V3.Legendre.Forms.Quarter.log_three_fourths
#print axioms OddZeta.V3.Legendre.Forms.Quarter.log_three_fourths

#check OddZeta.V3.Legendre.Forms.Quarter.log_five_ninths
#print axioms OddZeta.V3.Legendre.Forms.Quarter.log_five_ninths

#check OddZeta.V3.LogProduct.readings_degree
#print axioms OddZeta.V3.LogProduct.readings_degree

#check OddZeta.V3.LogProduct.readings_linear
#print axioms OddZeta.V3.LogProduct.readings_linear

#check OddZeta.V3.Legendre.Third.Dependent.Shear.normalized
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.normalized

#check OddZeta.V3.Legendre.Third.Dependent.Shear.change_reading
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.change_reading

#check OddZeta.V3.Legendre.Third.Dependent.Shear.change_class
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.change_class

#check OddZeta.V3.Legendre.Third.Dependent.Shear.class_kernel
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.class_kernel

#check OddZeta.V3.Legendre.Third.Dependent.Shear.algebraic_kernel
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.algebraic_kernel

#check OddZeta.V3.Legendre.Third.Dependent.Shear.equivalence
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.equivalence

#check OddZeta.V3.Legendre.Third.Dependent.Shear.transport_row
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.transport_row

#check OddZeta.V3.Legendre.Third.Dependent.Shear.rank_eq
#print axioms OddZeta.V3.Legendre.Third.Dependent.Shear.rank_eq

#check OddZeta.V3.Legendre.QuinticDyadic.quintic_infinite
#print axioms OddZeta.V3.Legendre.QuinticDyadic.quintic_infinite

#check OddZeta.V3.Legendre.QuinticDyadic.real_infinite
#print axioms OddZeta.V3.Legendre.QuinticDyadic.real_infinite

#check OddZeta.V3.Legendre.QuinticDyadic.marked_infinite
#print axioms OddZeta.V3.Legendre.QuinticDyadic.marked_infinite

#check OddZeta.V3.Legendre.QuinticDyadic.marked_eq_pole
#print axioms OddZeta.V3.Legendre.QuinticDyadic.marked_eq_pole

#check OddZeta.V3.Legendre.QuinticDyadic.double_pole
#print axioms OddZeta.V3.Legendre.QuinticDyadic.double_pole

#check OddZeta.V3.Legendre.QuinticDyadic.double_endpoint
#print axioms OddZeta.V3.Legendre.QuinticDyadic.double_endpoint

#check OddZeta.V3.Legendre.QuinticDyadic.endpoint_order
#print axioms OddZeta.V3.Legendre.QuinticDyadic.endpoint_order

#check OddZeta.V3.Legendre.QuinticDyadic.pole_order
#print axioms OddZeta.V3.Legendre.QuinticDyadic.pole_order

#check OddZeta.V3.Legendre.QuinticDyadic.marked_order
#print axioms OddZeta.V3.Legendre.QuinticDyadic.marked_order

#check OddZeta.V3.Legendre.QuinticDyadic.pair_span
#print axioms OddZeta.V3.Legendre.QuinticDyadic.pair_span

#check OddZeta.V3.Legendre.QuinticDyadic.pair_rank
#print axioms OddZeta.V3.Legendre.QuinticDyadic.pair_rank

#check OddZeta.V3.Legendre.QuinticDyadic.third_j_nonintegral
#print axioms OddZeta.V3.Legendre.QuinticDyadic.third_j_nonintegral

#check OddZeta.V3.Legendre.QuinticDyadic.third_nonCM
#print axioms OddZeta.V3.Legendre.QuinticDyadic.third_nonCM

#check OddZeta.V3.Legendre.Quintic.irreducible
#print axioms OddZeta.V3.Legendre.Quintic.irreducible

#check OddZeta.V3.Legendre.Quintic.exists_swap
#print axioms OddZeta.V3.Legendre.Quintic.exists_swap

#check OddZeta.V3.Legendre.Quintic.full_symmetric
#print axioms OddZeta.V3.Legendre.Quintic.full_symmetric

#check OddZeta.V3.Legendre.Quintic.gal_not_solvable
#print axioms OddZeta.V3.Legendre.Quintic.gal_not_solvable

#check OddZeta.V3.Legendre.Quintic.not_radical
#print axioms OddZeta.V3.Legendre.Quintic.not_radical

#check OddZeta.V3.Legendre.Forms.Quarter.quintic_tangent_exclusion
#print axioms OddZeta.V3.Legendre.Forms.Quarter.quintic_tangent_exclusion

#check OddZeta.V3.Legendre.Forms.Quarter.quintic_example
#print axioms OddZeta.V3.Legendre.Forms.Quarter.quintic_example

#check OddZeta.V3.Legendre.Forms.Quarter.branch_exp
#print axioms OddZeta.V3.Legendre.Forms.Quarter.branch_exp

#check OddZeta.V3.Legendre.Forms.Quarter.branch_deriv
#print axioms OddZeta.V3.Legendre.Forms.Quarter.branch_deriv

#check OddZeta.V3.Legendre.LogBridge.prior_le_radical_kernel
#print axioms OddZeta.V3.Legendre.LogBridge.prior_le_radical_kernel

#check OddZeta.V3.Legendre.LogBridge.quarterPole_mark_mem
#print axioms OddZeta.V3.Legendre.LogBridge.quarterPole_mark_mem

#check OddZeta.V3.Legendre.LogBridge.quarterPole_quintic_not_mem
#print axioms OddZeta.V3.Legendre.LogBridge.quarterPole_quintic_not_mem

#check OddZeta.V3.Legendre.LogBridge.read_quarterPole_quintic
#print axioms OddZeta.V3.Legendre.LogBridge.read_quarterPole_quintic

#check OddZeta.V3.Legendre.LogBridge.read_quarterPole_integral
#print axioms OddZeta.V3.Legendre.LogBridge.read_quarterPole_integral

#check OddZeta.V3.Legendre.LogBridge.quintic_pole_rank
#print axioms OddZeta.V3.Legendre.LogBridge.quintic_pole_rank

#check OddZeta.V3.Legendre.LogBridge.quintic_log_transcendental
#print axioms OddZeta.V3.Legendre.LogBridge.quintic_log_transcendental

#check OddZeta.V3.Legendre.LogBridge.quintic_difference_transcendental
#print axioms OddZeta.V3.Legendre.LogBridge.quintic_difference_transcendental

#check OddZeta.V3.OrdinaryMix.free_product
#print axioms OddZeta.V3.OrdinaryMix.free_product

#check OddZeta.V3.OrdinaryMix.simultaneous
#print axioms OddZeta.V3.OrdinaryMix.simultaneous

#check OddZeta.V3.OrdinaryMix.computed_rows
#print axioms OddZeta.V3.OrdinaryMix.computed_rows

#check OddZeta.V3.Legendre.Third.Dependent.Differential.kernel_degree
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.kernel_degree

#check OddZeta.V3.Legendre.Third.Dependent.Differential.decomposition
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.decomposition

#check OddZeta.V3.Legendre.Third.Dependent.Differential.relative_kernel
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.relative_kernel

#check OddZeta.V3.Legendre.Third.Dependent.Differential.arbitrary
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.arbitrary

#check OddZeta.V3.Legendre.Third.Dependent.preserve
#print axioms OddZeta.V3.Legendre.Third.Dependent.preserve

#check OddZeta.V3.Legendre.Third.Dependent.Tests.compare
#print axioms OddZeta.V3.Legendre.Third.Dependent.Tests.compare

#check OddZeta.V3.Legendre.Overlap.transcendental_fst
#print axioms OddZeta.V3.Legendre.Overlap.transcendental_fst

#check OddZeta.V3.Legendre.Overlap.reading_degree
#print axioms OddZeta.V3.Legendre.Overlap.reading_degree

#check OddZeta.V3.Legendre.Overlap.ordinary_degree
#print axioms OddZeta.V3.Legendre.Overlap.ordinary_degree

#check OddZeta.V3.Legendre.Overlap.quarter_parameter
#print axioms OddZeta.V3.Legendre.Overlap.quarter_parameter

#check OddZeta.V3.Legendre.Overlap.quarter_ordinary
#print axioms OddZeta.V3.Legendre.Overlap.quarter_ordinary

#check OddZeta.V3.Legendre.Overlap.quarter_example
#print axioms OddZeta.V3.Legendre.Overlap.quarter_example

#check OddZeta.V3.Lerch.Primitive.actual_local
#print axioms OddZeta.V3.Lerch.Primitive.actual_local

#check OddZeta.V3.Lerch.Rotation.Action.rank
#print axioms OddZeta.V3.Lerch.Rotation.Action.rank

#check OddZeta.V3.Lerch.Primitive.actualRanks
#print axioms OddZeta.V3.Lerch.Primitive.actualRanks

#check OddZeta.V3.OrdinaryMix.Examples.double_eq
#print axioms OddZeta.V3.OrdinaryMix.Examples.double_eq

#check OddZeta.V3.OrdinaryMix.Examples.four_mem
#print axioms OddZeta.V3.OrdinaryMix.Examples.four_mem

#check OddZeta.V3.OrdinaryMix.Examples.four_initial
#print axioms OddZeta.V3.OrdinaryMix.Examples.four_initial

#check OddZeta.V3.OrdinaryMix.Examples.four_selected
#print axioms OddZeta.V3.OrdinaryMix.Examples.four_selected

#check OddZeta.V3.OrdinaryMix.Examples.mixed
#print axioms OddZeta.V3.OrdinaryMix.Examples.mixed

#check OddZeta.V3.Legendre.Third.Dependent.Differential.ordinary_formula
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.ordinary_formula

#check OddZeta.V3.Legendre.Third.Dependent.Differential.residual_exchange
#print axioms OddZeta.V3.Legendre.Third.Dependent.Differential.residual_exchange

#check OddZeta.V3.Legendre.Third.Dependent.Kernel.exchange
#print axioms OddZeta.V3.Legendre.Third.Dependent.Kernel.exchange

#print OddZeta.V3.Legendre.LogBridge.Checks
#print OddZeta.V3.Legendre.LogBridge.Presentations
#check OddZeta.V3.Legendre.LogBridge.logs_eq
#print axioms OddZeta.V3.Legendre.LogBridge.logs_eq

#check OddZeta.V3.Legendre.LogBridge.Tower.extendByValues
#print axioms OddZeta.V3.Legendre.LogBridge.Tower.extendByValues

#check OddZeta.V3.Legendre.LogBridge.RowTests.free
#print axioms OddZeta.V3.Legendre.LogBridge.RowTests.free

#check OddZeta.V3.Legendre.LogBridge.Checks.rows
#print axioms OddZeta.V3.Legendre.LogBridge.Checks.rows

#check OddZeta.V3.Legendre.LogBridge.d1_eq
#print axioms OddZeta.V3.Legendre.LogBridge.d1_eq

#check OddZeta.V3.Legendre.LogBridge.gamma_retains
#print axioms OddZeta.V3.Legendre.LogBridge.gamma_retains

#check OddZeta.V3.Legendre.LogBridge.raw_three
#print axioms OddZeta.V3.Legendre.LogBridge.raw_three

#check OddZeta.V3.Legendre.LogBridge.towerD4
#print axioms OddZeta.V3.Legendre.LogBridge.towerD4

#check OddZeta.V3.Legendre.LogBridge.selectedD4
#print axioms OddZeta.V3.Legendre.LogBridge.selectedD4

#check OddZeta.V3.Legendre.LogBridge.fullD4
#print axioms OddZeta.V3.Legendre.LogBridge.fullD4

#check OddZeta.V3.Legendre.LogBridge.quinticD4
#print axioms OddZeta.V3.Legendre.LogBridge.quinticD4

/- v3.0.8-a: Section 8.6 principal-divisor construction (eq. (8.11)). -/
#check OddZeta.V3.Legendre.Third.Dependent.constructedPrincipal
#print axioms OddZeta.V3.Legendre.Third.Dependent.constructedPrincipal
#check OddZeta.V3.Legendre.Third.Dependent.constructedPrincipal_closed
#print axioms OddZeta.V3.Legendre.Third.Dependent.constructedPrincipal_closed
#check OddZeta.V3.Legendre.Third.Dependent.canonicalDifferential
#print axioms OddZeta.V3.Legendre.Third.Dependent.canonicalDifferential
#check OddZeta.V3.Legendre.Third.Dependent.exact_twice_constructed
#print axioms OddZeta.V3.Legendre.Third.Dependent.exact_twice_constructed
#check OddZeta.V3.Legendre.Third.Dependent.symmetric_constructed
#print axioms OddZeta.V3.Legendre.Third.Dependent.symmetric_constructed

/- v3.0.8-b: Section 7 general compact Beta rank (Thm 7.1, Lemma 7.2, Cor 7.3). -/
#check OddZeta.V3.AbelianSubvariety.compact_density
#print axioms OddZeta.V3.AbelianSubvariety.compact_density
#check OddZeta.V3.AbelianSubvariety.compact_fibre
#print axioms OddZeta.V3.AbelianSubvariety.compact_fibre
#check OddZeta.V3.AbelianSubvariety.evaluation_injective_of_dense
#print axioms OddZeta.V3.AbelianSubvariety.evaluation_injective_of_dense
#check OddZeta.V3.AbelianSubvariety.compact_independent_of_lemma72
#print axioms OddZeta.V3.AbelianSubvariety.compact_independent_of_lemma72
#check OddZeta.V3.AbelianSubvariety.CompactRankData.eq71
#print axioms OddZeta.V3.AbelianSubvariety.CompactRankData.eq71
#check OddZeta.V3.AbelianSubvariety.CompactRankData.basis_and_affine
#print axioms OddZeta.V3.AbelianSubvariety.CompactRankData.basis_and_affine
#check OddZeta.V3.AbelianSubvariety.poincare_full_rank
#print axioms OddZeta.V3.AbelianSubvariety.poincare_full_rank
#check OddZeta.V3.IncompleteBetaRank.card_fermatIndex
#print axioms OddZeta.V3.IncompleteBetaRank.card_fermatIndex
#check OddZeta.V3.IncompleteBetaRank.FullCompactBetaData.full_table_trdeg
#print axioms OddZeta.V3.IncompleteBetaRank.FullCompactBetaData.full_table_trdeg
#check OddZeta.V3.IncompleteBetaRank.FullCompactBetaData.subtable_rank
#print axioms OddZeta.V3.IncompleteBetaRank.FullCompactBetaData.subtable_rank
#check OddZeta.V3.IncompleteBetaRank.FullCompactBetaData.regularized_trdeg
#print axioms OddZeta.V3.IncompleteBetaRank.FullCompactBetaData.regularized_trdeg
#check OddZeta.V3.IncompleteBetaRank.beta_retains_of_compact
#print axioms OddZeta.V3.IncompleteBetaRank.beta_retains_of_compact

/- v3.0.8-c: Sections 7.4–7.7 explicit Fermat, Prop 7.6, and CM examples. -/
#check OddZeta.V3.FermatExplicit.rotation_char_injective
#print axioms OddZeta.V3.FermatExplicit.rotation_char_injective
#check OddZeta.V3.FermatExplicit.rotation_period_ne_zero
#print axioms OddZeta.V3.FermatExplicit.rotation_period_ne_zero
#check OddZeta.V3.FermatExplicit.beta_add_complement
#print axioms OddZeta.V3.FermatExplicit.beta_add_complement
#check OddZeta.V3.FermatExplicit.value_half_third_third
#print axioms OddZeta.V3.FermatExplicit.value_half_third_third
#check OddZeta.V3.FermatExplicit.counterexample_7_18_11_18
#print axioms OddZeta.V3.FermatExplicit.counterexample_7_18_11_18
#check OddZeta.V3.FermatTwoPrime.X_pow_sub_one_eq_prod
#print axioms OddZeta.V3.FermatTwoPrime.X_pow_sub_one_eq_prod
#check OddZeta.V3.FermatTwoPrime.eisenstein_binom_irreducible_rat
#print axioms OddZeta.V3.FermatTwoPrime.eisenstein_binom_irreducible_rat
#check OddZeta.V3.FermatTwoPrime.disk_series_summable_and_unit
#print axioms OddZeta.V3.FermatTwoPrime.disk_series_summable_and_unit
#check OddZeta.V3.FermatTwoPrime.cor75_sequence_exists
#print axioms OddZeta.V3.FermatTwoPrime.cor75_sequence_exists
#check OddZeta.V3.FermatCounting.proposition_7_6
#print axioms OddZeta.V3.FermatCounting.proposition_7_6
#check OddZeta.V3.EllipticCM.eq_7_10_F
#print axioms OddZeta.V3.EllipticCM.eq_7_10_F
#check OddZeta.V3.EllipticCM.eq_7_10_G
#print axioms OddZeta.V3.EllipticCM.eq_7_10_G
#check OddZeta.V3.EllipticCM.endpoint_11_14_passes_7_7
#print axioms OddZeta.V3.EllipticCM.endpoint_11_14_passes_7_7
#check OddZeta.V3.EllipticCM.cm_periods_mem_D3
#print axioms OddZeta.V3.EllipticCM.cm_periods_mem_D3
#check OddZeta.V3.EllipticCM.real_cm_linearIndependent
#print axioms OddZeta.V3.EllipticCM.real_cm_linearIndependent

/- v3.0.8-d: Constructed D4 tower from Sections 4–7 and Section 8.6. -/
#check OddZeta.V3.Legendre.LogBridge.lerch_retains_of_section4
#print axioms OddZeta.V3.Legendre.LogBridge.lerch_retains_of_section4
#check OddZeta.V3.Legendre.LogBridge.double_retains_of_section5
#print axioms OddZeta.V3.Legendre.LogBridge.double_retains_of_section5
#check OddZeta.V3.Legendre.LogBridge.towerD4_from_sections
#print axioms OddZeta.V3.Legendre.LogBridge.towerD4_from_sections
#check OddZeta.V3.Legendre.LogBridge.selectedD4_constructed
#print axioms OddZeta.V3.Legendre.LogBridge.selectedD4_constructed
#check OddZeta.V3.Legendre.LogBridge.fullD4_constructed
#print axioms OddZeta.V3.Legendre.LogBridge.fullD4_constructed
#check OddZeta.V3.Legendre.LogBridge.quinticD4_constructed
#print axioms OddZeta.V3.Legendre.LogBridge.quinticD4_constructed

/- v3.0.8-e: Unified Theorem 1.1 and Section 9.1 eq. (9.1). -/
#check OddZeta.V3.JointMain.joint_union_independent
#print axioms OddZeta.V3.JointMain.joint_union_independent
#check OddZeta.V3.JointMain.theorem_1_1_part1
#print axioms OddZeta.V3.JointMain.theorem_1_1_part1
#check OddZeta.V3.JointMain.theorem_1_1_part2
#print axioms OddZeta.V3.JointMain.theorem_1_1_part2
#check OddZeta.V3.JointMain.theorem_1_1_part3
#print axioms OddZeta.V3.JointMain.theorem_1_1_part3
#check OddZeta.V3.JointMain.theorem_1_1_part4
#print axioms OddZeta.V3.JointMain.theorem_1_1_part4
#check OddZeta.V3.JointMain.eq_9_1_linear_independent
#print axioms OddZeta.V3.JointMain.eq_9_1_linear_independent
#check OddZeta.V3.DyadicInjection.sat_mod_two_pow_injective
#print axioms OddZeta.V3.DyadicInjection.sat_mod_two_pow_injective
#check OddZeta.V3.DyadicInjection.fg_two_adic_separated
#print axioms OddZeta.V3.DyadicInjection.fg_two_adic_separated
#check OddZeta.V3.DyadicInjection.fg_mod_two_pow_limit_injective
#print axioms OddZeta.V3.DyadicInjection.fg_mod_two_pow_limit_injective
#check OddZeta.V3.DyadicInjection.cochain_two_torsion_kernel
#print axioms OddZeta.V3.DyadicInjection.cochain_two_torsion_kernel
#check OddZeta.V3.DyadicInjection.fg_dyadic_rational_injective
#print axioms OddZeta.V3.DyadicInjection.fg_dyadic_rational_injective
#check OddZeta.V3.DyadicInjection.directed_dyadic_rational_injective
#print axioms OddZeta.V3.DyadicInjection.directed_dyadic_rational_injective
#check OddZeta.V3.DyadicInjection.dyadic_linearIndependent_of_rat
#print axioms OddZeta.V3.DyadicInjection.dyadic_linearIndependent_of_rat
#check OddZeta.V3.DyadicInjection.odd_nonsplit_of_dyadic_injection
#print axioms OddZeta.V3.DyadicInjection.odd_nonsplit_of_dyadic_injection
#check OddZeta.V3.TateObstruction.ker_baseChange_eq_span_of_injective
#print axioms OddZeta.V3.TateObstruction.ker_baseChange_eq_span_of_injective
#check OddZeta.V3.TateObstruction.eigen_support_le
#print axioms OddZeta.V3.TateObstruction.eigen_support_le
#check OddZeta.V3.TateObstruction.trunc_lift_unique
#print axioms OddZeta.V3.TateObstruction.trunc_lift_unique
#check OddZeta.V3.TateObstruction.lift_iff_obstruction_zero
#print axioms OddZeta.V3.TateObstruction.lift_iff_obstruction_zero
#check OddZeta.V3.TateObstruction.descending_lifts_span
#print axioms OddZeta.V3.TateObstruction.descending_lifts_span
#check OddZeta.V3.TateObstruction.tateComparisonOfObstructions
#print axioms OddZeta.V3.TateObstruction.tateComparisonOfObstructions
#check OddZeta.V3.TateObstruction.span_of_obstructions
#print axioms OddZeta.V3.TateObstruction.span_of_obstructions
#check OddZeta.V3.TateObstruction.reducedRowOfObstructions
#print axioms OddZeta.V3.TateObstruction.reducedRowOfObstructions
#check OddZeta.V3.TateObstruction.tateComparisonOfDyadicTowers
#print axioms OddZeta.V3.TateObstruction.tateComparisonOfDyadicTowers
#check OddZeta.V3.TateObstruction.span_of_dyadic_towers
#print axioms OddZeta.V3.TateObstruction.span_of_dyadic_towers
