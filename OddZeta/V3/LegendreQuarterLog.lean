module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuarterData
public import OddZeta.V3.LegendreDifferentials
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuarterLog · v3.0.3

The third integral with the order-four characteristic is the sum of
a first integral and a real logarithm. Differentiation on the angular
line keeps the complete endpoint in the same identity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set MeasureTheory

variable {m s : ℝ}

/-- The two linear factors of the numerator of the angular derivative. -/
theorem factors (hm : m ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    (1-(1-d m)*x)*(1-(1+d m)*x) = 1-2*x+m*x^2 := by
  calc
    _ = 1-2*x+(1-d m^2)*x^2 := by ring
    _ = _ := by rw [d_sq hm]; ring

/-- Derivative on the whole angular line, including the branch angles. -/
theorem angular_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (angular m)
      ((1-d m)*((1-(1-d m)*X a)*(1-(1+d m)*X a)) / D m a^3) a := by
  rw [factors hm]
  unfold angular
  convert (((hasDerivAt_sin a).const_mul (1-d m)).mul (hasDerivAt_cos a)).fun_div
    (D_deriv hm a) (D_pos hm a).ne' using 1
  simp only [Pi.mul_apply]
  have hd := D_pos hm a
  unfold X'
  field_simp
  ring_nf
  rw [D_sq hm, cos_sq']
  unfold X
  ring

/-- A primitive with no branch choice since both factors are positive. -/
def primitive (m a : ℝ) : ℝ := log (1-angular m a) - log (1+angular m a)

/-- The derivative of the logarithm has the desired third-kind and
first-kind parts, with the exact multipliers. -/
theorem primitive_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (primitive m)
      (4*d m*((D m a)⁻¹/(1-m*t m*X a)) - 2*(1+d m)*(D m a)⁻¹) a := by
  let r := (1-d m)*((1-(1-d m)*X a)*(1-(1+d m)*X a)) / D m a^3
  have hw : HasDerivAt (angular m) r a := angular_deriv hm a
  have h₁ : HasDerivAt (fun x => 1-angular m x) (0-r) a :=
    (hasDerivAt_const a (1:ℝ)).sub hw
  have h₂ : HasDerivAt (fun x => 1+angular m x) (0+r) a :=
    (hasDerivAt_const a (1:ℝ)).add hw
  obtain ⟨hn,hp⟩ := angular_pos hm a
  have he :
      (0-r)/(1-angular m a) - (0+r)/(1+angular m a) =
        4*d m*((D m a)⁻¹/(1-m*t m*X a)) - 2*(1+d m)*(D m a)⁻¹ := by
    calc
      _ = -2*r / ((1-angular m a)*(1+angular m a)) := by
        field_simp
        ring
      _ = _ := by
        have hD := D_pos hm a
        have hq := third_pos hm (t_closed hm) (X_mem a)
        rw [mt hm] at hq
        rw [angular_product hm, mt hm]
        dsimp only [r]
        field_simp
        ring
  rw [← he]
  exact (h₁.log hn.ne').sub (h₂.log hp.ne')

/-- Evaluation of the regular primitive at the principal amplitude. -/
theorem primitive_angle (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    primitive m (angle s) = log (ratio m s) := by
  obtain ⟨hn,hp⟩ := angular_pos hm (angle s)
  rw [primitive, ← Real.log_div hn.ne' hp.ne', angular_angle hm hs, ratio]

/-- The actual integral identity on the closed positive arc, including
the complete integral at the right endpoint. -/
theorem third_log (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    4*d m * P m s (t m) = log (ratio m s) + 2*(1+d m) * F m s := by
  have h₁ : Continuous (fun a => 4*d m*((D m a)⁻¹/(1-m*t m*X a))) :=
    continuous_const.mul (third_cont hm (t_closed hm))
  have h₂ : Continuous (fun a => 2*(1+d m)*(D m a)⁻¹) :=
    continuous_const.mul (inv_D_cont hm)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive m)
    (f' := fun a => 4*d m*((D m a)⁻¹/(1-m*t m*X a)) - 2*(1+d m)*(D m a)⁻¹)
    (a := 0) (b := angle s) (fun a _ => primitive_deriv hm a)
    ((h₁.sub h₂).intervalIntegrable ..)
  have hz : primitive m 0 = 0 := by simp [primitive, angular]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← (P_eq hm hs (t_closed hm)).2, ← (F_eq hm hs).2,
    primitive_angle hm hs, hz, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

/-- Equivalent formula in the tangent coordinates of the example. -/
theorem third_tangent (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    4*d m * P m s (t m) = log (-g m s) + 2*(1+d m) * F m s := by
  rw [neg_g hm hs]
  exact third_log hm hs

/-- At the complete endpoint the logarithmic contribution vanishes. -/
theorem third_one (hm : m ∈ Ioo (0:ℝ) 1) :
    4*d m * P m 1 (t m) = 2*(1+d m) * K m := by
  have hr : ratio m 1 = 1 := by simp [ratio, k]
  rw [third_log hm (show (1:ℝ) ∈ Icc 0 1 by simp), hr, Real.log_one, zero_add, K]

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
