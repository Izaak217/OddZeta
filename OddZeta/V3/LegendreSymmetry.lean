module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSymmetry · v3.0.0

The exact symmetry identity for the actual three kinds on the
closed unit square. The proof integrates a continuous angular kernel,
so there is no limiting interchange at a branch point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Scalar normalization after the trigonometric substitution. -/
theorem combine (A d e u : ℝ) (hu : 1-u ≠ 0) :
    A * (d / (1-u)) - (A+e)*d = d*(u*A/(1-u)-e) := by
  field_simp
  ring

/-- The continuous kernel gives the exact value of the normalized
third-kind combination, including the boundary A(0)=A(1)=0. -/
theorem representation (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    A m t * P m s t - (A m t + G m t) * F m s =
      ∫ a in 0..angle s, ∫ b in 0..angle t, kernel m a b := by
  rw [(P_eq hm hs ht).2,(F_eq hm hs).2,(G_eq hm ht).2]
  simp_rw [integral_kernel hm]
  have h₁ : Continuous (fun x => A m t * ((D m x)⁻¹ / (1-m*t*X x))) :=
    continuous_const.mul (third_cont hm ht)
  have h₂ : Continuous (fun x => (A m t + ∫ a in 0..angle t, D m a) * (D m x)⁻¹) :=
    continuous_const.mul (inv_D_cont hm)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro a _
  have he : Y m (angle t) = y m t := by rw [← y_X hm (angle_mem _),X_angle ht]
  simp only [slope,he,X_angle ht]
  have hy : A m t * t = y m t := by
    by_cases ht' : t = 0
    · simp [ht',y,poly]
    exact div_mul_cancel₀ _ ht'
  rw [← hy,mul_right_comm m (X a) t,
    show m*X a*(A m t*t) = m*t*X a * A m t by ring]
  exact combine _ _ _ _ (third_pos hm ht (X_mem a)).ne'

/-- The symmetry identity (5) for the three actual Legendre integrals.
No independence assumption is needed. -/
theorem symmetry (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    A m t * P m s t - (A m t + G m t) * F m s =
      A m s * P m t s - (A m s + G m s) * F m t := by
  rw [representation hm hs ht,representation hm ht hs]
  exact kernel_swap_integral hm _ _

/-- One order of an interior pair determines the other by rational operations. -/
theorem reversed (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    P m t s =
      (A m t * P m s t - (A m t + G m t) * F m s + (A m s + G m s) * F m t) / A m s := by
  rw [symmetry hm ⟨hs.1.le,hs.2.le⟩ ht,sub_add_cancel,mul_div_cancel_left₀ _ (A_pos hm hs).ne']

/-- At s=1 the identity gives the complete third-kind integral directly. -/
theorem complete_third (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    P m 1 t = ((A m t + G m t) * K m - E m * F m t) / A m t := by
  have he := symmetry hm (show (1:ℝ) ∈ Icc 0 1 by simp) ⟨ht.1.le,ht.2.le⟩
  have h₁ : A m 1 = 0 := by simp [A,y,poly]
  rw [h₁,zero_mul,zero_add,zero_sub] at he
  rw [eq_div_iff (A_pos hm ht).ne',K,E,mul_comm (P _ _ _)]
  linarith


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
