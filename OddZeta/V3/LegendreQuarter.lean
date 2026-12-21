module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuarterLog
public import OddZeta.V3.LegendreQuarterFirst
public import OddZeta.V3.LegendreBounds
public import OddZeta.V3.LegendreSymmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuarter · v3.0.3

Evaluation of the actual first, second and third integrals at the
distinguished endpoint of the order-four examples. The diagonal
logarithm is also computed for each of the three rational parameters.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set

variable {m : ℝ}

/-- Value of the positive ordinate at the marked argument. -/
theorem y_t (hm : m ∈ Ioo (0:ℝ) 1) : y m (t m) = d m * t m := by
  have h₁ : 1-t m = d m * t m := by
    have hd := d_pos hm
    unfold t
    field_simp
    ring
  have h₂ : 1-m*t m = d m := by rw [mt hm]; ring
  rw [y, poly, h₁, h₂, show t m*(d m*t m)*d m = (d m*t m)^2 by ring,
    Real.sqrt_sq (mul_pos (d_pos hm) (t_mem hm).1).le]

/-- The factor in the symmetric third-integral formula. -/
theorem A_t (hm : m ∈ Ioo (0:ℝ) 1) : A m (t m) = d m := by
  rw [A, y_t hm, mul_div_cancel_right₀ _ (t_mem hm).1.ne']

/-- The original radical on the diagonal. -/
theorem k_t (hm : m ∈ Ioo (0:ℝ) 1) : k m (t m) = (1-d m)*t m := by
  rw [k_y hm (t_closed hm), y_t hm, mt hm, show 1-(1-d m) = d m by ring,
    mul_div_cancel_left₀ _ (d_pos hm).ne']

/-- The normalized tangent quotient on the diagonal is the positive
complementary modulus. -/
theorem ratio_t (hm : m ∈ Ioo (0:ℝ) 1) : ratio m (t m) = d m := by
  have hh := (angular_pos hm (angle (t m))).2
  rw [angular_angle hm (t_closed hm)] at hh
  rw [ratio, div_eq_iff hh.ne', k_t hm, t]
  have hd := d_pos hm
  field_simp
  ring

/-- The diagonal value of the logarithm in the tangent expression. -/
theorem log_t (hm : m ∈ Ioo (0:ℝ) 1) : log (-g m (t m)) = log (d m) := by
  rw [neg_g hm (t_closed hm), ratio_t hm]

/-- The complete third-kind identity determines the second integral at
the marked argument, including its algebraic correction. -/
theorem G_t (hm : m ∈ Ioo (0:ℝ) 1) :
    G m (t m) = (E m + 1 - d m) / 2 := by
  have he := complete_third hm (t_mem hm)
  rw [A_t hm, F_t hm, eq_div_iff (d_pos hm).ne'] at he
  apply mul_right_cancel₀ (K_pos hm).ne'
  linear_combination third_one hm / 4 - he

/-- Explicit elimination of the third integral on the diagonal. -/
theorem P_t (hm : m ∈ Ioo (0:ℝ) 1) :
    P m (t m) (t m) = (log (d m) + (1+d m)*K m) / (4*d m) := by
  have he := third_log hm (t_closed hm)
  rw [ratio_t hm, F_t hm] at he
  rw [eq_div_iff (mul_pos (by norm_num) (d_pos hm)).ne']
  linear_combination he

/-- The three ordinary and third-kind substitutions hold simultaneously
with no period independence hypothesis. -/
theorem diagonal (hm : m ∈ Ioo (0:ℝ) 1) :
    F m (t m) = K m / 2 ∧
    G m (t m) = (E m + 1 - d m) / 2 ∧
    P m (t m) (t m) = (log (d m) + (1+d m)*K m) / (4*d m) :=
  ⟨F_t hm, G_t hm, P_t hm⟩

/-- The normalized logarithmic contribution of the one-third example. -/
theorem log_third :
    log (-g (1/3) (t (1/3))) / 4 = (log 2 - log 3) / 8 := by
  rw [log_t (m := 1/3) (by constructor <;> norm_num), d,
    show (1:ℝ)-1/3 = 2/3 by norm_num, Real.log_sqrt (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  ring

/-- First normalized logarithmic contribution in the product example. -/
theorem log_three_fourths :
    log (-g (3/4) (t (3/4))) / 4 = -log 2 / 4 := by
  have h : d (3/4) = 1/2 := by
    rw [d, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [log_t (m := 3/4) (by constructor <;> norm_num), h,
    Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]

/-- Second normalized logarithmic contribution in the product example. -/
theorem log_five_ninths :
    log (-g (5/9) (t (5/9))) / 4 = (log 2 - log 3) / 4 := by
  have h : d (5/9) = 2/3 := by
    rw [d, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [log_t (m := 5/9) (by constructor <;> norm_num), h,
    Real.log_div (by norm_num) (by norm_num)]

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
