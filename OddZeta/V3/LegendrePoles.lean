module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendrePoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendrePoles · v3.0.0

The pole pair of the normalized third-kind differential. The
translation is computed using the actual Weierstrass point addition.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open WeierstrassCurve

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {x y : K}

/-- Adding the marked branch point replaces the abscissa X by m/X. -/
theorem add_marked_x (h : (model K p).Nonsingular x y) (hx : x ≠ 0) :
    (model K p).addX x 0 ((model K p).slope x 0 y 0) = (parameter p:K) / x := by
  have he := (Affine.equation_iff ..).mp h.1
  rw [Affine.slope_of_X_ne hx,Affine.addX]
  simp [model,curve,Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine,WeierstrassCurve.map] at he ⊢
  rw [div_pow,he]
  field_simp
  ring

/-- The corresponding ordinate becomes −mY/X². -/
theorem add_marked_y (h : (model K p).Nonsingular x y) (hx : x ≠ 0) :
    (model K p).addY x 0 y ((model K p).slope x 0 y 0) =
      -(parameter p:K)*y / x^2 := by
  rw [Affine.addY,Affine.negAddY,add_marked_x h hx,Affine.slope_of_X_ne hx]
  simp [Affine.negY,model,curve,Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine,WeierstrassCurve.map]
  field_simp
  ring

omit [DecidableEq K] in
/-- A nonsingular point written using equal coordinates. -/
theorem rename_some {a b : K} (h : (model K p).Nonsingular x y) (ha : x = a) (hb : y = b) :
    ∃ h' : (model K p).Nonsingular a b, Affine.Point.some _ _ h = .some _ _ h' := by
  subst a b
  exact ⟨h,rfl⟩

/-- The pole P + Q has coordinates (1/t,−v/t²) after scaling X = mx, Y = my.
Before scaling these are precisely (1/(mt),−v/(mt²)). -/
theorem pole_coordinates (hp : 1 < p) (hl : 1 < l) {v : K} (hv : v^2 = (radicand p l:K)) :
    ∃ h' : (model K p).Nonsingular ((argument l:K)⁻¹) (-v / (argument l:K)^2),
      point hp hl hv + marked K hp = .some _ _ h' := by
  have hm : (parameter p:K) ≠ 0 := Rat.cast_ne_zero.mpr
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hp).ne'))
  have ht : (argument l:K) ≠ 0 := Rat.cast_ne_zero.mpr
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hl).ne'))
  have hx : (abscissa p l:K) ≠ 0 := by
    rw [abscissa_eq,Rat.cast_mul]
    exact mul_ne_zero hm ht
  rw [point,marked,Affine.Point.add_of_X_ne hx]
  refine rename_some _ ?_ ?_
  · rw [add_marked_x (nonsingular hp hl hv) hx,abscissa_eq,Rat.cast_mul]
    field_simp
  rw [add_marked_y (nonsingular hp hl hv) hx,abscissa_eq,Rat.cast_mul]
  field_simp

/-- Translation by Q and subtraction of Q agree exactly, even before
passing to the rationalized group. -/
theorem add_eq_sub_marked (hp : 1 < p) (P : Points K p) :
    P + marked K hp = P - marked K hp := by
  have h := marked_two K hp
  rw [show (2:ℤ) = 1+1 by decide,add_smul,one_smul] at h
  rw [sub_eq_add_neg,← eq_neg_of_add_eq_zero_left h]

/-- The displacement of the two opposite poles is twice the path displacement. -/
theorem pole_displacement (hp : 1 < p) (P : Points K p) :
    (P + marked K hp) - -(P + marked K hp) = (2:ℤ) • (P - marked K hp) := by
  rw [add_eq_sub_marked,sub_neg_eq_add,show (2:ℤ) = 1+1 by decide,add_smul,one_smul]


end OddZeta.V3.Legendre

#lint+ docBlameThm
