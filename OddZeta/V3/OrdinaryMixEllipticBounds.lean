module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixQuadrature
public import OddZeta.V3.OrdinaryMixLegendreField
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixEllipticBounds · v3.0.0

Uniform bounds on the nonsingular square chart of the complete
elliptic integral, for every real parameter between zero and one third.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology

namespace Oracle

open SquareChart Real

variable {m x y : ℝ}

/-- The polynomial under the square root. -/
def rad (m t : ℝ) : ℝ := den 0 t * den m t

/-- Both factors lie between 1/3 and 1 on the unit interval. -/
theorem den_bounds (hm : 0 ≤ m) (hm' : m ≤ 1/3) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1/3 ≤ den m x ∧ den m x ≤ 1 := by
  unfold den
  constructor
  · nlinarith [sq_nonneg (x-1/2),mul_le_mul_of_nonneg_right hm' (sq_nonneg x)]
  nlinarith [mul_nonneg hm (sq_nonneg x)]

/-- The slope of each quadratic factor is bounded in absolute value by two. -/
theorem den_lip (hm : 0 ≤ m) (hm' : m ≤ 1/3) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) : |den m y - den m x| ≤ 2*(y-x) := by
  have hx' := hxy.trans hy
  have hy' := hx.trans hxy
  have he : den m y - den m x = ((2-m)*(x+y)-2)*(y-x) := by unfold den; ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hxy)
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (show 0 ≤ 2-m by linarith) (add_nonneg hx hy')]
  linarith [mul_nonneg hm (add_nonneg hx hy')]

/-- The product polynomial has Lipschitz constant four. -/
theorem rad_lip (hm : 0 ≤ m) (hm' : m ≤ 1/3) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) : |rad m x - rad m y| ≤ 4*(y-x) := by
  have h₀ := den_bounds (m := 0) le_rfl (by norm_num) (hx.trans hxy) hy
  have h₁ := den_bounds hm hm' hx (hxy.trans hy)
  have he : rad m x - rad m y =
      (den 0 x - den 0 y) * den m x + den 0 y * (den m x - den m y) := by
    unfold rad
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (den_pos (show m < 1 by linarith) x),
    abs_of_pos (den_pos zero_lt_one y),abs_sub_comm (den 0 x),abs_sub_comm (den m x)]
  have ha := den_lip (m := 0) le_rfl (by norm_num) hx hxy hy
  have hb := den_lip hm hm' hx hxy hy
  linarith only [ha,hb,
    mul_le_of_le_one_right (abs_nonneg (den 0 y - den 0 x)) h₁.2,
    mul_le_of_le_one_left (abs_nonneg (den m y - den m x)) h₀.2]

/-- No branch point is reached on the square chart. -/
theorem rad_pos (hm : m ≤ 1/3) (t : ℝ) : 0 < rad m t :=
  mul_pos (den_pos zero_lt_one _) (den_pos (by linarith) _)

/-- The square root stays at least 1/3. -/
theorem sqrt_lower (hm : 0 ≤ m) (hm' : m ≤ 1/3) (hx : 0 ≤ x)
    (hx' : x ≤ 1) : 1/3 ≤ √(rad m x) := by
  have h₀ := den_bounds (m := 0) le_rfl (by norm_num) hx hx'
  have h₁ := den_bounds hm hm' hx hx'
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (rad_pos hm' x).le,pow_two]
  exact mul_le_mul h₀.1 h₁.1 (by norm_num) (den_pos zero_lt_one _).le

/-- A uniform Lipschitz bound for the full nonsingular integrand. -/
theorem elliptic_lip (hm : 0 ≤ m) (hm' : m ≤ 1/3) :
    Lipschitz (fun t => 1/√(rad m t)) 54 := by
  intro x y hx hxy hy
  let a := √(rad m x)
  let b := √(rad m y)
  have ha : 1/3 ≤ a := sqrt_lower hm hm' hx (hxy.trans hy)
  have hb : 1/3 ≤ b := sqrt_lower hm hm' (hx.trans hxy) hy
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hd : (1/3:ℝ)*(1/3)*(2/3) ≤ a*b*(a+b) := by
    exact mul_le_mul (mul_le_mul ha hb (by norm_num) ha'.le) (by linarith)
      (by norm_num) (mul_pos ha' hb').le
  have he : 1/b-1/a = (rad m x - rad m y)/(a*b*(a+b)) := by
    rw [← sq_sqrt (rad_pos hm' x).le,← sq_sqrt (rad_pos hm' y).le]
    change 1/b-1/a = (a^2-b^2)/(a*b*(a+b))
    field_simp
    ring
  change |1/b-1/a| ≤ _
  rw [he,abs_div,abs_of_pos (by positivity : 0 < a*b*(a+b)),div_le_iff₀ (by positivity),
    Nat.cast_ofNat]
  linarith only [rad_lip hm hm' hx hxy hy,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hxy)]

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
