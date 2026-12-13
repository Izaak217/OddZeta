import OddZeta
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Audit of the OddZeta exports, v0.2.0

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
      if names.isEmpty then throwError "Empty chapter {m}"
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
  if count != 28 || thms == 0 then throwError "Only {count} chapters and {thms} theorems found"
  logInfo m!"Axiom audit passed for {count} chapters and {total} imported constants, including {thms} theorem entries. Union of axioms: {used.toList}."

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
