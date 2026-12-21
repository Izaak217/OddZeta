module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSubstitution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unregularized incomplete beta at arbitrary positive parameters · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {a b t : ℝ}

/-- The existing unregularized interval integral in parameter-first order. -/
abbrev value (a b t : ℝ) : ℝ := beta t a b

/-- The boundary contribution from integration by parts. -/
def boundary (a b t : ℝ) : ℝ := t^a * (1-t)^b

/-- No upper-endpoint singularity occurs before one. -/
theorem right_cont (ht : t ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (1-u)^b) (uIcc 0 t) := by
  rw [uIcc_of_le ht.1.le]
  exact (continuousOn_const.sub continuousOn_id).rpow_const
    fun _ hu ↦ Or.inl (sub_pos.mpr (hu.2.trans_lt ht.2)).ne'

/-- Integrability at zero holds for every positive first parameter.
The second parameter may be any real number. -/
theorem integrable (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    IntervalIntegrable (betaDensity a b) volume 0 t :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).mul_continuousOn
    (right_cont ht (b-1))

/-- The two shifted densities split the unshifted integral. -/
theorem split (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    value (a+1) b t + value a (b+1) t = value a b t := by
  unfold value beta
  rw [← intervalIntegral.integral_add (integrable (by linarith : 0 < a+1) ht b)
    (integrable ha ht _)]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le ht.1.le]
  intro u hu
  have hu' : 0 < 1-u := sub_pos.mpr (hu.2.trans ht.2)
  have hu0 := hu.1
  simp only [betaDensity,add_sub_cancel_right,rpow_sub hu0,rpow_sub hu',rpow_one]
  field_simp
  ring

/-- If the second parameter is one, only an algebraic power remains. -/
theorem right_one (ha : 0 < a) (t : ℝ) : value a 1 t = t^a / a := by
  simp only [value,beta,betaDensity,sub_self,rpow_zero,mul_one]
  rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow ha.ne',sub_zero]

/-- The corresponding evaluation for first parameter one. -/
theorem left_one (hb : 0 < b) (t : ℝ) : value 1 b t = (1-(1-t)^b) / b := by
  simp only [value,beta,betaDensity,sub_self,rpow_zero,one_mul]
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u^(b-1)),
    integral_rpow (Or.inl (by linarith)),sub_add_cancel,sub_zero,one_rpow]

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
