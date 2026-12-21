module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreComplementary
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreCorrection · v3.0.0

The explicit vanishing boundary term computes the second component
on the complementary segment.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- The angular difference of the first and second integrands. -/
theorem difference (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    (D m a)⁻¹ - D m a = m*X a / D m a := by
  have hd := D_pos hm a
  field_simp
  linarith [D_sq hm a]

/-- The discrepancy is the derivative of an explicit function
vanishing at both endpoints. -/
theorem boundary_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (boundary m) (correction m a - ((D m a)⁻¹ - D m a)) a := by
  rw [difference hm]
  unfold boundary
  convert (((hasDerivAt_sin a).const_mul m).mul (hasDerivAt_cos a)).fun_div
    (D_deriv hm a) (D_pos hm a).ne' using 1
  simp only [Pi.mul_apply]
  have hd := D_pos hm a
  unfold correction X'
  field_simp
  ring_nf
  rw [D_sq hm,cos_sq']
  unfold X
  ring

/-- The transformed coefficient is continuous everywhere. -/
theorem correction_cont (hm : m ∈ Ioo (0:ℝ) 1) : Continuous (correction m) := by
  unfold correction
  apply Continuous.div
  · fun_prop
  · exact (D_cont m).pow _
  exact fun a => pow_ne_zero _ (D_pos hm a).ne'

/-- The complete first integral in angle coordinates. -/
theorem K_eq (hm : m ∈ Ioo (0:ℝ) 1) :
    K m = ∫ a in 0..π/2, (D m a)⁻¹ := by
  rw [K,(F_eq hm (show (1:ℝ) ∈ Icc 0 1 by simp)).2,angle_one]

/-- The complete second integral in angle coordinates. -/
theorem E_eq (hm : m ∈ Ioo (0:ℝ) 1) :
    E m = ∫ a in 0..π/2, D m a := by
  rw [E,(G_eq hm (show (1:ℝ) ∈ Icc 0 1 by simp)).2,angle_one]

/-- Evaluation of the second integral after the complementary substitution. -/
theorem correction_integral (hm : m ∈ Ioo (0:ℝ) 1) :
    (∫ a in 0..π/2, correction m a) = K m - E m := by
  have h₁ := (inv_D_cont hm).intervalIntegrable (μ := volume) 0 (π/2)
  have h₂ := (D_cont m).intervalIntegrable (μ := volume) 0 (π/2)
  have h₃ := (correction_cont hm).intervalIntegrable (μ := volume) 0 (π/2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := boundary m) (f' := fun a => correction m a - ((D m a)⁻¹ - D m a))
    (a := 0) (b := π/2) (fun a _ => boundary_deriv hm a) (h₃.sub (h₁.sub h₂))
  rw [intervalIntegral.integral_sub h₃ (h₁.sub h₂),intervalIntegral.integral_sub h₁ h₂,
    ← K_eq hm,← E_eq hm] at h
  have hz : boundary m (π/2) - boundary m 0 = 0 := by simp [boundary]
  exact sub_eq_zero.mp (h.trans hz)


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
