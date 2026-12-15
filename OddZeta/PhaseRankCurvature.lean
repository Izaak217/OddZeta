module

import Batteries.Tactic.Lint
public import OddZeta.PhaseColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankCurvature · v0.3.1

Exact first and second divided differences of the restored phase.
Only the stated inverse-cube pointwise remainder is used.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

namespace Conic

variable {Z X k b c d x y z u v w : ℝ}

/-- The polynomial plus the first two reciprocal powers at a fixed offset. -/
def smooth (k b c d x : ℝ) : ℝ := k*x+b+c/x+d/x^2

/-- The first divided difference cancels the intercept. -/
theorem first (hx : 0 < x) (hy : 0 < y) (hyx : y-x ≠ 0) (k b c d : ℝ) :
    (smooth k b c d y - smooth k b c d x)/(y-x) =
      k - (c+d*(1/x+1/y))/(x*y) := by
  unfold smooth
  field_simp
  ring

/-- Exact second divided difference on unsorted points. The affine
part cancels and the leading term has numerator c. -/
theorem second (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hyx : y-x ≠ 0) (hzx : z-x ≠ 0) (hzy : z-y ≠ 0) (k b c d : ℝ) :
    ((smooth k b c d z - smooth k b c d x)/(z-x) -
     (smooth k b c d y - smooth k b c d x)/(y-x))/(z-y) =
       (c+d*(1/x+1/y+1/z))/(x*y*z) := by
  rw [first hx hz hzx,first hx hy hyx]
  field_simp
  ring

/-- The error of a single secant slope on the spaced rows. -/
theorem secant_error (s : Sizes Z X k c d) (p : Close Z X k b c d x u)
    (q : Close Z X k b c d y v) (hyx : Z^5 < |y-x|) :
    |(v-u)/(y-x) - (smooth k b c d y-smooth k b c d x)/(y-x)| ≤
      (2*(Z/X^3))/Z^5 := by
  have hZ : 0 < Z := by linarith [s.large]
  have hX : 0 < X := by linarith [s.start]
  have hx := hX.trans_le p.left
  have hy := hX.trans_le q.left
  have hu : |u-smooth k b c d x| ≤ Z/X^3 := p.close.trans
    (div_le_div_of_nonneg_left hZ.le (by positivity) (pow_le_pow_left₀ hX.le p.left 3))
  have hv : |v-smooth k b c d y| ≤ Z/X^3 := q.close.trans
    (div_le_div_of_nonneg_left hZ.le (by positivity) (pow_le_pow_left₀ hX.le q.left 3))
  rw [← sub_div,abs_div,show v-u-(smooth k b c d y-smooth k b c d x) =
    (v-smooth k b c d y)-(u-smooth k b c d x) by ring]
  apply div_le_div₀ (by positivity) _ (by positivity) hyx.le
  exact (abs_sub _ _).trans ((add_le_add hv hu).trans_eq (by ring))

/-- Collinearity of the perturbed points would force the exact divided
difference to be small by two factors of the minimum spacing. -/
theorem curvature_error (s : Sizes Z X k c d) (p : Close Z X k b c d x u)
    (q : Close Z X k b c d y v) (r : Close Z X k b c d z w)
    (hyx : Z^5 < |y-x|) (hzx : Z^5 < |z-x|) (hzy : Z^5 < |z-y|)
    (he : (y-x)*(w-u) = (z-x)*(v-u)) :
    |(c+d*(1/x+1/y+1/z))/(x*y*z)| ≤ 4*(Z/X^3)/Z^5/Z^5 := by
  have hZ : 0 < Z := by linarith [s.large]
  have hX : 0 < X := by linarith [s.start]
  have ht : 0 < Z^5 := by positivity
  have hyx' := abs_pos.mp (ht.trans hyx)
  have hzx' := abs_pos.mp (ht.trans hzx)
  have hzy' := abs_pos.mp (ht.trans hzy)
  have hcol : (w-u)/(z-x) = (v-u)/(y-x) := by
    rw [div_eq_div_iff hzx' hyx']
    linarith only [he]
  have h₁ := secant_error s p r hzx
  have h₂ := secant_error s p q hyx
  rw [hcol,abs_sub_comm] at h₁
  rw [← second (hX.trans_le p.left) (hX.trans_le q.left) (hX.trans_le r.left)
    hyx' hzx' hzy' k b c d,abs_div]
  apply div_le_div₀ (by positivity) _ ht hzy.le
  exact (abs_sub_le _ ((v-u)/(y-x)) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Conic

end OddZeta.Search.Phase
end

#lint+ docBlameThm
