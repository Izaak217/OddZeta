module

import Batteries.Tactic.Lint
public import OddZeta.PhaseRankCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankNoLine · v0.3.1

Spaced points in the restored window cannot form a collinear triple.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

namespace Conic

variable {Z X k b c d x y z u v w : ℝ}

/-- Multiplication by the product of the three abscissae costs less than
the saving from the two short-interval spacings. -/
theorem small_numerator (s : Sizes Z X k c d) (p : Close Z X k b c d x u)
    (q : Close Z X k b c d y v) (r : Close Z X k b c d z w)
    (he : |(c+d*(1/x+1/y+1/z))/(x*y*z)| ≤ 4*(Z/X^3)/Z^5/Z^5) :
    |c+d*(1/x+1/y+1/z)| ≤ 4/Z^2 := by
  have hZ : 1 ≤ Z := by linarith [s.large]
  have hZ' := zero_lt_one.trans_le hZ
  have hX : 0 < X := by linarith [s.start]
  have hx := hX.trans_le p.left
  have hy := hX.trans_le q.left
  have hz := hX.trans_le r.left
  have hp : 0 < x*y*z := by positivity
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  refine he.trans ?_
  have hxyz : x*y*z ≤ (Z*X)^3 := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul p.right q.right hy.le (by positivity)) r.right hz.le
      (by positivity)
  calc
    _ ≤ 4*(Z/X^3)/Z^5/Z^5 * (Z*X)^3 := mul_le_mul_of_nonneg_left hxyz (by positivity)
    _ = 4/Z^6 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hZ (by decide))

/-- A slowly growing inverse-square coefficient is negligible relative
to the nonzero inverse-linear coefficient. -/
theorem reciprocal_bound (s : Sizes Z X k c d) (hX : Z^3 ≤ X)
    (hx : X ≤ x) (hy : X ≤ y) (hz : X ≤ z) :
    |d*(1/x+1/y+1/z)| ≤ 3/Z^2 := by
  have hZ : 0 < Z := by linarith [s.large]
  have ht : 0 < X := by linarith [s.start]
  have hx' := ht.trans_le hx
  have hy' := ht.trans_le hy
  have hz' := ht.trans_le hz
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/x+1/y+1/z)]
  calc
    _ ≤ Z*(1/Z^3 + 1/Z^3 + 1/Z^3) := by
      apply mul_le_mul s.second _ (by positivity) hZ.le
      exact add_le_add (add_le_add
        (one_div_le_one_div_of_le (by positivity) (hX.trans hx))
        (one_div_le_one_div_of_le (by positivity) (hX.trans hy)))
        (one_div_le_one_div_of_le (by positivity) (hX.trans hz))
    _ = _ := by field_simp;ring

/-- A three-point secant cannot have zero area under just the original
third-order error bound and the quantitative spacing. -/
theorem no_line (s : Sizes Z X k c d) (hX : Z^3 ≤ X)
    (p : Close Z X k b c d x u) (q : Close Z X k b c d y v) (r : Close Z X k b c d z w)
    (hyx : Z^5 < |y-x|) (hzx : Z^5 < |z-x|) (hzy : Z^5 < |z-y|) :
    (y-x)*(w-u) ≠ (z-x)*(v-u) := by
  intro he
  have hz : 0 < Z := by linarith [s.large]
  have h₁ := small_numerator s p q r (curvature_error s p q r hyx hzx hzy he)
  have h₂ := reciprocal_bound s hX p.left q.left r.left
  have ht : |c| ≤ 7/Z^2 := by
    have h := abs_sub (c+d*(1/x+1/y+1/z)) (d*(1/x+1/y+1/z))
    rw [add_sub_cancel_right] at h
    exact h.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hb := s.nonzero.trans (mul_le_mul_of_nonneg_left ht hz.le)
  rw [show Z*(7/Z^2)=7/Z by field_simp,le_div_iff₀ hz] at hb
  linarith only [hb,s.large]

end Conic

end OddZeta.Search.Phase
end

#lint+ docBlameThm
