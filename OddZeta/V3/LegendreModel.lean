module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreOval
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreModel · v3.0.0

The bounded oval mapped to actual points on the scaled monic
Weierstrass model, for arbitrary real parameter.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


open WeierstrassCurve

/-- The monic Weierstrass model for an arbitrary real m. -/
def realCurve (m : ℝ) : WeierstrassCurve ℝ := ⟨0,-(1+m),0,m,0⟩

/-- The actual group on that model. -/
abbrev RealPoints (m : ℝ) := (realCurve m).toAffine.Point

/-- Smoothness in the open parameter interval. -/
theorem real_elliptic (hm : m ∈ Ioo (0:ℝ) 1) : (realCurve m).IsElliptic := by
  have he : (realCurve m).Δ = 16*m^2*(1-m)^2 := by
    unfold realCurve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    ring
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [he]
  have hp := hm.1
  have hq := sub_pos.mpr hm.2
  positivity

/-- Simultaneous scaling realizes each real point on the monic model. -/
theorem nonsingular (hm : m ∈ Ioo (0:ℝ) 1) (hy : y^2 = poly m x) :
    (realCurve m).toAffine.Nonsingular (m*x) (m*y) := by
  let := real_elliptic hm
  rw [← Affine.equation_iff_nonsingular,Affine.equation_iff]
  simp [realCurve,WeierstrassCurve.toAffine]
  rw [mul_pow,hy,poly]
  ring

/-- Affine point corresponding to a pair of coordinates. -/
def affine (hm : m ∈ Ioo (0:ℝ) 1) (hy : y^2 = poly m x) : RealPoints m :=
  .some _ _ (nonsingular hm hy)

/-- Marked two-torsion endpoint. -/
def origin (hm : m ∈ Ioo (0:ℝ) 1) : RealPoints m :=
  .some 0 0 (by simpa using nonsingular hm (show (0:ℝ)^2 = poly m 0 by simp [poly]))

/-- A point in the bounded oval, in the global real parameter. -/
def position (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) : RealPoints m :=
  affine hm (ord_sq hm u)

/-- The position at parameter zero is the marked point. -/
theorem position_zero (hm : m ∈ Ioo (0:ℝ) 1) : position hm 0 = origin hm := by
  rw [position,affine,origin,Affine.Point.some.injEq]
  simp [(at_zero hm).1,(at_zero hm).2.1]

/-- The marked translation at parameter u. -/
def disp (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) : RealPoints m := position hm u - origin hm

/-- Zero displacement implies the joint winding identities. -/
theorem disp_period (hm : m ∈ Ioo (0:ℝ) 1) (hu : disp hm u = 0) :
    ∃ n : ℤ, u = n*(2*K m) ∧ second hm u = n*(2*E m) := by
  rw [disp,sub_eq_zero,position,affine,origin,Affine.Point.some.injEq] at hu
  exact return_period hm ((mul_eq_zero.mp hu.1).resolve_left hm.1.ne')

/-- The slope of an ordinary chord is unchanged by the scaling. -/
theorem chord_slope (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ≠ a) (y b : ℝ) :
    (realCurve m).toAffine.slope (m*x) (m*a) (m*y) (m*b) = (y-b)/(x-a) := by
  rw [Affine.slope_of_X_ne (mul_right_injective₀ hm.1.ne' |>.ne hx),
    ← mul_sub,← mul_sub,mul_div_mul_left _ _ hm.1.ne']

/-- The scaled addition formulas specialized to this curve. -/
theorem chord_coords (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ≠ a) (y b : ℝ) :
    let M := (realCurve m).toAffine
    let r := M.slope (m*x) (m*a) (m*y) (m*b)
    M.addX (m*x) (m*a) r = ((y-b)/(x-a))^2 + (1+m-m*(x+a)) ∧
      M.addY (m*x) (m*a) (m*y) r =
        -((y-b)/(x-a))*(M.addX (m*x) (m*a) r - m*x) - m*y := by
  dsimp only
  rw [chord_slope hm hx]
  simp [Affine.addY,Affine.negAddY,Affine.addX,Affine.negY,realCurve,
    WeierstrassCurve.toAffine]
  constructor <;> ring


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
