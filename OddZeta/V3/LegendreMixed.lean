module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDifferentials
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreMixed · v3.0.0

Integration of the mixed derivative over a compact rectangle gives
a symmetric expression. All integrability conditions are established here.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- The derivative giving the kernel plus the second-kind correction.
The equality is proved on the whole real line, avoiding endpoint limits. -/
theorem primitive_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    HasDerivAt (fun t => (D m a)⁻¹ * slope m (X a) t)
      (kernel m a b + (D m a)⁻¹ * D m b) b := by
  have hn := third_pos hm (X_mem a) (X_mem b)
  have ha := D_pos hm a
  have hb := D_pos hm b
  have he : 2*m^2*X a^2*poly m (X b) =
      m^2*X a^2*(Y m b * X' b * D m b) := by
    rw [Y_mul_X' hm]
    ring
  unfold slope
  convert (((Y_deriv hm b).const_mul (m*X a)).fun_div
    ((hasDerivAt_const b (1:ℝ)).sub ((X_deriv b).const_mul (m*X a))) hn.ne').const_mul
    (D m a)⁻¹ using 1
  simp only [Pi.sub_apply,zero_sub]
  rw [kernel,numerator,he,← D_sq hm b]
  field_simp
  ring

/-- Integration in the second angular variable. -/
theorem integral_kernel (hm : m ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    (∫ z in 0..b, kernel m a z) =
      (D m a)⁻¹ * (slope m (X a) b - ∫ z in 0..b, D m z) := by
  have ha : Continuous (fun x : ℝ => (a,x)) := continuous_const.prodMk continuous_id
  have hk := (kernel_cont hm).comp ha
  simp only [Function.comp_def,Function.uncurry_def] at hk
  have hc : Continuous (fun z => (D m a)⁻¹ * D m z) :=
    continuous_const.mul (D_cont m)
  have hd : Continuous (fun z => kernel m a z + (D m a)⁻¹ * D m z) := hk.add hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => (D m a)⁻¹ * slope m (X a) z)
    (f' := fun z => kernel m a z + (D m a)⁻¹ * D m z)
    (a := 0) (b := b) (fun z _ => primitive_deriv hm a z)
    (hd.intervalIntegrable ..)
  rw [intervalIntegral.integral_add (hk.intervalIntegrable ..) (hc.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,slope_zero,mul_zero,sub_zero] at he
  rw [mul_sub]
  exact eq_sub_iff_add_eq.mpr he

/-- A continuous kernel can be integrated in either order on the closed rectangle. -/
theorem kernel_swap_integral (hm : m ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    (∫ x in 0..a, ∫ z in 0..b, kernel m x z) =
      ∫ z in 0..b, ∫ x in 0..a, kernel m z x := by
  have hi : IntegrableOn (Function.uncurry (kernel m)) (uIoc 0 a ×ˢ uIoc 0 b) :=
    ((kernel_cont hm).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hi]
  apply intervalIntegral.integral_congr
  intro z _
  apply intervalIntegral.integral_congr
  exact fun x _ => kernel_swap m x z


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
