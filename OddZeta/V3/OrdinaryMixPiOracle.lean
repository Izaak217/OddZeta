module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixQuadrature
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixPiOracle · v3.0.0

An explicit rational enclosure for π by integrating four times
the derivative of the arctangent over the unit interval.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Oracle

/-- Rational samples of 4/(1+t²), already exact at every precision. -/
def piNode (t : ℚ) (_ : ℕ) : ℚ := 4/(1+t^2)

/-- Rational enclosure program for π. -/
def pi : Enclosure := quad 8 piNode

/-- The samples need no rounding. -/
theorem pi_nodes : Nodes (fun t => 4/(1+t^2)) piNode := by
  intro t _ _ k hk
  push_cast [piNode]
  rw [sub_self,abs_zero]
  positivity

/-- A Lipschitz bound on the unit interval. -/
theorem pi_lipschitz : Lipschitz (fun t => 4/(1+t^2)) 8 := by
  intro x y hx hxy hy
  have hy₀ : 0 ≤ y := hx.trans hxy
  have hx' : (0:ℝ) < 1+x^2 := by positivity
  have hy' : (0:ℝ) < 1+y^2 := by positivity
  have hyx := sub_nonneg.mpr hxy
  have h : 1 ≤ (1+y^2)*(1+x^2) :=
    one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  have he : 4/(1+y^2) - 4/(1+x^2) =
      -(4*(x+y)*(y-x))/((1+y^2)*(1+x^2)) := by field_simp; ring
  rw [he,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4*(x+y)*(y-x)),
    abs_of_pos (mul_pos hy' hx'),Nat.cast_ofNat]
  exact (div_le_self (by positivity) h).trans
    (mul_le_mul_of_nonneg_right (by linarith) hyx)

/-- Every positive requested precision brackets π. -/
theorem pi_valid : Brackets Real.pi pi := by
  have hc : Continuous (fun t : ℝ => 4/(1+t^2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  have he : (∫ t in (0:ℝ)..1, 4/(1+t^2)) = Real.pi := by
    simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul,
      integral_inv_one_add_sq,Real.arctan_one,Real.arctan_zero]
    ring
  rw [← he]
  exact quad_valid (by decide) hc pi_lipschitz pi_nodes

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
