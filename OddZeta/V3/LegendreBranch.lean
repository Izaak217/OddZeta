module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreBranch · v3.0.0

Local analytic square roots through prescribed points, the complex cubic
and the two affine pole coordinates of the third-kind differential.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Chart

open Filter Topology Set

variable {m t v z u c : ℂ}


/-- Complex cubic in the original coordinate. -/
def cubic (m z : ℂ) : ℂ := z*(1-z)*(1-m*z)

/-- A square root with a prescribed value u at any point where f = u² ≠ 0. -/
def branch (f : ℂ → ℂ) (u z : ℂ) : ℂ := u * ((f z / u^2)^((2:ℂ)⁻¹))

/-- The branch is on the curve. -/
theorem branch_sq (f : ℂ → ℂ) (hu : u ≠ 0) (z : ℂ) :
    branch f u z ^ 2 = f z := by
  rw [branch,mul_pow,Complex.cpow_ofNat_inv_pow]
  field_simp

/-- This choice gives the exact specified sign. -/
theorem branch_eq {f : ℂ → ℂ} (hu : u ≠ 0) (hf : f c = u^2) :
    branch f u c = u := by
  rw [branch,hf,div_self (pow_ne_zero _ hu),Complex.one_cpow,mul_one]

/-- In a neighborhood of c the branch is analytic. -/
theorem branch_analytic {f : ℂ → ℂ} (hu : u ≠ 0) (hf : f c = u^2)
    (ha : AnalyticAt ℂ f c) : AnalyticAt ℂ (branch f u) c := by
  apply analyticAt_const.mul
  apply (ha.div_const).cpow analyticAt_const
  rw [hf,div_self (pow_ne_zero _ hu)]
  exact Complex.one_mem_slitPlane

/-- The complex cubic is entire. -/
theorem cubic_analytic (m c : ℂ) : AnalyticAt ℂ (cubic m) c := by
  unfold cubic
  fun_prop

/-- Third-kind differential coefficient in the original affine coordinate. -/
def coeff (m t v z u : ℂ) : ℂ := (2*v/t)*((1/(2*u))/(1-m*t*z))

/-- Common abscissa for the pair of opposite poles. -/
def poleX (m t : ℂ) : ℂ := (m*t)⁻¹

/-- Ordinate at the translate by the marked two-torsion point. -/
def poleY (m t v : ℂ) : ℂ := -v/(m*t^2)

/-- This is a point over the correct abscissa. -/
theorem pole_sq (hm : m ≠ 0) (ht : t ≠ 0) (hv : v^2 = cubic m t) :
    cubic m (poleX m t) = poleY m t v ^ 2 := by
  rw [poleX,poleY,div_pow,neg_sq,hv,cubic,cubic]
  field_simp
  ring

/-- The pole ordinate is nonzero away from the branch locus. -/
theorem pole_ne_zero (hm : m ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) :
    poleY m t v ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr hv) (mul_ne_zero hm (pow_ne_zero _ ht))

/-- The third-kind denominator vanishes at exactly the pole abscissa. -/
theorem denom_ne_zero (hm : m ≠ 0) (ht : t ≠ 0) (hz : z ≠ poleX m t) :
    1 - m*t*z ≠ 0 := by
  intro he
  apply hz
  rw [poleX,← one_div,eq_div_iff (mul_ne_zero hm ht),mul_comm]
  exact (sub_eq_zero.mp he).symm

/-- The rational cancellation at a pole is exact on the punctured chart. -/
theorem cancel (hm : m ≠ 0) (ht : t ≠ 0) (hz : z ≠ poleX m t) (hu : u ≠ 0) :
    (z - poleX m t)*coeff m t v z u = poleY m t v / u := by
  have hd := denom_ne_zero hm ht hz
  have he : z - poleX m t = -(1-m*t*z)/(m*t) := by
    rw [poleX]
    field_simp
    ring
  rw [he,coeff,poleY,← mul_div_assoc,← mul_div_assoc,
    neg_div,neg_mul,div_mul_eq_mul_div,neg_div,div_right_comm _ (m*t) (1-m*t*z),
    mul_div_cancel_left₀ _ hd]
  field_simp

end OddZeta.V3.Legendre.Forms.Chart

#lint+ docBlameThm
