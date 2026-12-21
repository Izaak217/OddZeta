module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendrePullback
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreDifferentials · v3.0.0

The mixed derivative kernel and its symmetry on the full angular
rectangle, including endpoint angles.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Derivative of the positive angular square root. -/
theorem D_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (D m) (-m * X' a / (2 * D m a)) a := by
  have h := ((hasDerivAt_const a (1:ℝ)).sub ((X_deriv a).const_mul m)).sqrt
    (one_sub_pos hm (X_mem a).2).ne'
  unfold D
  simpa only [Pi.sub_apply,zero_sub,neg_mul] using h

/-- The angular ordinate derivative, including both endpoints. -/
theorem Y_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (Y m) (poly' m (X a) / D m a) a := by
  unfold Y
  convert ((hasDerivAt_sin a).mul (hasDerivAt_cos a)).mul (D_deriv hm a) using 1
  simp only [Pi.mul_apply]
  have hd := D_pos hm a
  unfold X'
  field_simp
  ring_nf
  rw [D_sq hm]
  unfold poly' X
  rw [cos_sq']
  ring

/-- The part of the chain rule that contains the derivative of sin². -/
theorem Y_mul_X' (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    Y m a * X' a * D m a = 2 * poly m (X a) := by
  rw [← Y_sq hm]
  unfold Y X'
  ring

/-- Numerator of the mixed derivative after removal of the two
first-kind measure factors. -/
def numerator (m s t : ℝ) : ℝ :=
  m*s*poly' m t*(1-m*s*t) + 2*m^2*s^2*poly m t - (1-m*t)*(1-m*s*t)^2

/-- Expanded polynomial identity in the two original parameters. -/
theorem numerator_eq (m s t : ℝ) : numerator m s t =
    -1 + m*(s+t) - 2*m^2*s*t + m^2*s*t*(s+t) - m^2*s^2*t^2 := by
  unfold numerator poly' poly
  ring

/-- Symmetry holds polynomially for all real arguments. -/
theorem numerator_swap (m s t : ℝ) : numerator m s t = numerator m t s := by
  rw [numerator_eq,numerator_eq]
  ring

/-- Continuous angular kernel after including both measure factors. -/
def kernel (m a b : ℝ) : ℝ :=
  numerator m (X a) (X b) / ((D m a * D m b) * (1-m*X a*X b)^2)

/-- Symmetry of the full kernel. -/
theorem kernel_swap (m a b : ℝ) : kernel m a b = kernel m b a := by
  rw [kernel,kernel,numerator_swap,mul_comm (D m a),mul_right_comm m (X a) (X b)]

/-- The first primitive remaining in the mixed derivative calculation. -/
def slope (m s b : ℝ) : ℝ := m*s*Y m b / (1-m*s*X b)

/-- The primitive vanishes at the branch point with no limiting convention. -/
theorem slope_zero (m s : ℝ) : slope m s 0 = 0 := by simp [slope,Y]

/-- The kernel is continuous even at the sides and corners of the integration rectangle. -/
theorem kernel_cont (hm : m ∈ Ioo (0:ℝ) 1) :
    Continuous (Function.uncurry (kernel m)) := by
  change Continuous (fun z : ℝ × ℝ => numerator m (X z.1) (X z.2) /
    ((D m z.1 * D m z.2) * (1-m*X z.1*X z.2)^2))
  apply Continuous.div
  · unfold numerator poly' poly X
    fun_prop
  · unfold D X
    fun_prop
  exact fun z => mul_ne_zero
    (mul_ne_zero (D_pos hm _).ne' (D_pos hm _).ne')
    (pow_ne_zero _ (third_pos hm (X_mem z.1) (X_mem z.2)).ne')


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
