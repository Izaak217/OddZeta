module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration by parts through the singular lower endpoint · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {a b t : ℝ}

/-- Integration by parts on the actual interval, using derivatives only in
the open interval. Integrability, rather than boundedness, suffices at zero. -/
theorem parts (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    a * value a (b+1) t - b * value (a+1) b t = boundary a b t := by
  let f := fun x : ℝ ↦ x^a
  let g := fun x : ℝ ↦ (1-x)^b
  let f' := fun x : ℝ ↦ a * x^(a-1)
  let g' := fun x : ℝ ↦ -b * (1-x)^(b-1)
  have hc : ContinuousOn f (uIcc 0 t) := (continuous_rpow_const ha.le).continuousOn
  have hd : ∀ x ∈ Ioo (min 0 t) (max 0 t), HasDerivAt f (f' x) x := by
    rw [min_eq_left ht.1.le,max_eq_right ht.1.le]
    exact fun _ hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
  have he : ∀ x ∈ Ioo (min 0 t) (max 0 t), HasDerivAt g (g' x) x := by
    rw [min_eq_left ht.1.le,max_eq_right ht.1.le]
    intro x hx
    have hr : 0 < 1-x := sub_pos.mpr (hx.2.trans ht.2)
    have hd' := ((hasDerivAt_const x (1 : ℝ)).sub
      (hasDerivAt_id' x)).rpow_const (p := b) (Or.inl hr.ne')
    simpa [g,g'] using! hd'
  have hf : IntervalIntegrable f' volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).const_mul a
  have hg : IntervalIntegrable g' volume 0 t :=
    ((right_cont ht (b-1)).intervalIntegrable).const_mul (-b)
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hc (right_cont ht b) hd he hf hg
  have hh (x : ℝ) : f' x * g x + f x * g' x =
      a * betaDensity a (b+1) x - b * betaDensity (a+1) b x := by
    simp only [f,f',g,g',betaDensity,add_sub_cancel_right]
    ring
  change (∫ x in (0 : ℝ)..t, f' x * g x + f x * g' x) = f t * g t - f 0 * g 0 at h
  simp_rw [hh] at h
  rw [intervalIntegral.integral_sub ((integrable ha ht (b+1)).const_mul a)
    ((integrable (by linarith : 0 < a+1) ht b).const_mul b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hz : f 0 = 0 := Real.zero_rpow ha.ne'
  rw [hz,zero_mul,sub_zero] at h
  exact h

/-- Raising the first parameter subtracts the boundary contribution. -/
theorem raise_left (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    value (a+1) b t = (a * value a b t - boundary a b t) / (a+b) := by
  apply (eq_div_iff (add_pos ha hb).ne').mpr
  linear_combination a * split ha ht b - parts ha ht b

/-- Raising the second parameter adds the same boundary contribution. -/
theorem raise_right (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    value a (b+1) t = (b * value a b t + boundary a b t) / (a+b) := by
  apply (eq_div_iff (add_pos ha hb).ne').mpr
  linear_combination b * split ha ht b + parts ha ht b

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
