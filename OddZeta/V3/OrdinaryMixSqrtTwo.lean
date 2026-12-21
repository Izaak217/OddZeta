module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixEnclosures
public import OddZeta.V3.OrdinaryMixSlopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSqrtTwo · v3.0.0

An explicit algebraic irrational with a proven rational enclosure algorithm.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

/-- The ordinary input can be genuinely algebraic. -/
theorem sqrtTwo_algebraic : IsAlgebraic ℚ (Real.sqrt 2) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [Real.sq_sqrt (by norm_num)]
  exact mem_algebraicClosure_iff.mp (by norm_num : (2:ℝ) ∈ algebraicClosure ℚ ℝ)

/-- The same example satisfies the period-field membership test. -/
theorem sqrtTwo_mem : (Real.sqrt 2:ℂ) ∈ curvePeriodField := by
  have ha : (Real.sqrt 2:ℂ) ∈ AlgNumbers := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    exact mem_algebraicClosure_iff.mp (by norm_num : ((2:ℝ):ℂ) ∈ AlgNumbers)
  exact curvePeriodField.algebraMap_mem ⟨_,ha⟩

/-- Rational brackets by taking the integer square root of 2d². -/
def sqrtTwo : Enclosure := fun d =>
  let k := Nat.sqrt (2*d^2)
  ((k:ℚ)/d,((k:ℚ)+1)/d)

/-- All positive precision requests meet the required absolute width. -/
theorem sqrtTwo_brackets : Brackets (Real.sqrt 2) sqrtTwo := by
  intro d hd
  let k := Nat.sqrt (2*d^2)
  have hp : 0 < (d:ℝ) := by positivity
  have hl : (k:ℝ)^2 ≤ 2*(d:ℝ)^2 := by exact_mod_cast Nat.sqrt_le' (2*d^2)
  have hu : 2*(d:ℝ)^2 < ((k:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' (2*d^2)
  have he : (Real.sqrt 2 * (d:ℝ))^2 = 2*(d:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  change (((k:ℚ)/d : ℚ):ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ ((((k:ℚ)+1)/d:ℚ):ℝ) ∧
    ((k:ℚ)+1)/d - (k:ℚ)/d ≤ 1/d
  push_cast
  constructor
  · rw [div_le_iff₀ hp]
    exact le_of_sq_le_sq (hl.trans_eq he.symm) (by positivity)
  constructor
  · rw [le_div_iff₀ hp]
    exact le_of_sq_le_sq (he.le.trans hu.le) (by positivity)
  · rw [← sub_div,add_sub_cancel_left]

/-- The single ordinary algebraic example meets all three input tests. -/
theorem sqrtTwo_inputs :
    Periods (fun _ : Unit => .inr (Real.sqrt 2)) ∧
    InitialLI (fun _ : Unit => .inr (Real.sqrt 2)) ∧
    Encloses (fun _ : Unit => .inr (Real.sqrt 2)) (fun _ => sqrtTwo) := by
  refine ⟨?_,singleton_iff.mpr irrational_sqrt_two,?_⟩
  · rintro _ _ he
    cases he
    exact sqrtTwo_mem
  · rintro _ _ he
    cases he
    exact sqrtTwo_brackets

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
