module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreForms · v3.0.0

The actual first, second and third Legendre integrals on the unit
interval and their regular angular coordinate.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Legendre cubic in the original, unscaled coordinate. -/
def poly (m x : ℝ) : ℝ := x*(1-x)*(1-m*x)

/-- Its derivative with respect to x. -/
def poly' (m x : ℝ) : ℝ := 1 - 2*(1+m)*x + 3*m*x^2

/-- Positive sheet of the Legendre curve. -/
def y (m x : ℝ) : ℝ := √(poly m x)

/-- The first-kind differential coefficient. -/
def omega (m x : ℝ) : ℝ := 1 / (2*y m x)

/-- The second-kind differential coefficient. -/
def eta (m x : ℝ) : ℝ := (1-m*x) * omega m x

/-- The third-kind differential coefficient with characteristic mt. -/
def third (m t x : ℝ) : ℝ := omega m x / (1-m*t*x)

/-- The first incomplete integral in the original parameterization. -/
def F (m s : ℝ) : ℝ := ∫ x in 0..s, omega m x

/-- The second incomplete integral in the original parameterization. -/
def G (m s : ℝ) : ℝ := ∫ x in 0..s, eta m x

/-- The third incomplete integral in the original parameterization. -/
def P (m s t : ℝ) : ℝ := ∫ x in 0..s, third m t x

/-- The first complete integral. -/
def K (m : ℝ) : ℝ := F m 1

/-- The second complete integral. -/
def E (m : ℝ) : ℝ := G m 1

/-- The algebraic multiplier in the symmetry formula. -/
def A (m t : ℝ) : ℝ := y m t / t

/-- The trigonometric substitution. -/
def X (a : ℝ) : ℝ := sin a ^ 2

/-- Derivative of the trigonometric substitution. -/
def X' (a : ℝ) : ℝ := 2*sin a*cos a

/-- The positive square root after the trigonometric substitution. -/
def D (m a : ℝ) : ℝ := √(1-m*X a)

/-- The signed ordinate along the trigonometric parameterization. -/
def Y (m a : ℝ) : ℝ := sin a * cos a * D m a

/-- Amplitude of a point on the positive sheet. -/
def angle (s : ℝ) : ℝ := arcsin (√s)

/-- The cubic has the displayed derivative. -/
theorem poly_deriv (m x : ℝ) : HasDerivAt (poly m) (poly' m x) x := by
  unfold poly poly'
  convert ((hasDerivAt_id' x).mul ((hasDerivAt_const x (1:ℝ)).sub
    (hasDerivAt_id' x))).mul ((hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_id' x).const_mul m)) using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

/-- For every real angle the substituted argument lies in the unit interval. -/
theorem X_mem (a : ℝ) : X a ∈ Icc (0:ℝ) 1 := by
  exact ⟨sq_nonneg _,by unfold X; nlinarith [sin_sq_add_cos_sq a,sq_nonneg (cos a)]⟩

/-- The trigonometric substitution has the claimed derivative. -/
theorem X_deriv (a : ℝ) : HasDerivAt X (X' a) a := by
  unfold X X'
  convert (hasDerivAt_sin a).pow 2 using 1
  norm_num

/-- The first-kind denominator stays nonzero for the entire real line
after substitution. -/
theorem one_sub_pos (hm : m ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ≤ 1) : 0 < 1-m*x := by
  have h := mul_le_mul_of_nonneg_left hx hm.1.le
  linarith [hm.2]

/-- Positive denominator on the entire parameter square. -/
theorem third_pos (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : 0 < 1-m*t*s := by
  rw [mul_assoc]
  exact one_sub_pos hm ((mul_le_mul_of_nonneg_right ht.2 hs.1).trans (by simpa using hs.2))

/-- Strict positivity of the angular factor. -/
theorem D_pos (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) : 0 < D m a :=
  sqrt_pos.mpr (one_sub_pos hm (X_mem a).2)

/-- Square of the angular factor. -/
theorem D_sq (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) : D m a ^ 2 = 1-m*X a :=
  sq_sqrt (one_sub_pos hm (X_mem a).2).le

/-- The ordinate is positive at every interior endpoint. -/
theorem y_pos (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < y m t :=
  sqrt_pos.mpr (mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (one_sub_pos hm ht.2.le))

/-- Nonzero coefficient for solving for an omitted order. -/
theorem A_pos (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < A m t :=
  div_pos (y_pos hm ht) ht.1

/-- The amplitude belongs to the first quadrant. -/
theorem angle_mem (s : ℝ) : angle s ∈ Icc (0:ℝ) (π/2) :=
  ⟨arcsin_nonneg.mpr (sqrt_nonneg _),arcsin_le_pi_div_two _⟩

/-- The amplitude returns the stated argument exactly. -/
theorem X_angle (hs : s ∈ Icc (0:ℝ) 1) : X (angle s) = s := by
  have h : √s ≤ 1 := by simpa using sqrt_le_sqrt hs.2
  rw [X,angle,sin_arcsin (by linarith [sqrt_nonneg s]) h,sq_sqrt hs.1]

/-- The full interval ends at π/2. -/
theorem angle_one : angle 1 = π/2 := by simp [angle]


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
