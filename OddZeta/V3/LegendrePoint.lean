module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreCurve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendrePoint · v3.0.0

The actual points and the action of rational automorphisms in
Mathlib's Weierstrass group law.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open WeierstrassCurve

/-- The model viewed over the chosen extension field. -/
abbrev model (K : Type*) [Field K] [CharZero K] (p : ℕ) : Affine K :=
  (curve p).toAffine.baseChange K

/-- The actual group of nonsingular affine points including infinity. -/
abbrev Points (K : Type*) [Field K] [CharZero K] (p : ℕ) := (model K p).Point

variable {K : Type*} [Field K] [CharZero K]

/-- Smoothness persists over every characteristic-zero field. -/
theorem model_elliptic (K : Type*) [Field K] [CharZero K] (hp : 1 < p) :
    (model K p).IsElliptic := by
  let := elliptic hp
  exact inferInstanceAs ((curve p).map (algebraMap ℚ K)).IsElliptic

/-- The monic cubic equation is exactly the affine equation of the model. -/
theorem equation_iff (p : ℕ) (x : ℚ) (y : K) :
    (model K p).Equation (x:K) y ↔ y^2 = (cubic p x:K) := by
  rw [Affine.equation_iff]
  simp [model,curve,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,WeierstrassCurve.toAffine,cubic]
  ring_nf

/-- Every pair constructed from a square root is nonsingular on the scaled model. -/
theorem nonsingular (hp : 1 < p) (hl : 1 < l) {v : K}
    (hv : v^2 = (radicand p l:K)) :
    (model K p).Nonsingular (abscissa p l:K) ((parameter p:K)*v) := by
  let := model_elliptic K hp
  rw [← Affine.equation_iff_nonsingular,equation_iff,cubic_abscissa
    (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hl),mul_pow,hv,Rat.cast_mul,
    sq (parameter p),Rat.cast_mul,sq]

/-- The point (1/(p l), v/p) with the prescribed unscaled ordinate v. -/
def point (hp : 1 < p) (hl : 1 < l) {v : K} (hv : v^2 = (radicand p l:K)) :
    Points K p := .some _ _ (nonsingular hp hl hv)

/-- Nonsingularity at the marked endpoint. -/
theorem marked_nonsingular (K : Type*) [Field K] [CharZero K] (hp : 1 < p) :
    (model K p).Nonsingular 0 0 := by
  let := model_elliptic K hp
  rw [← Affine.equation_iff_nonsingular]
  simpa [cubic] using (equation_iff p 0 (0:K)).mpr (by simp [cubic])

/-- The marked two-torsion point Q. -/
def marked (K : Type*) [Field K] [CharZero K] (hp : 1 < p) : Points K p :=
  .some 0 0 (marked_nonsingular K hp)

/-- The marked point is different from the group origin. -/
theorem marked_ne_zero (K : Type*) [Field K] [CharZero K] (hp : 1 < p) :
    marked K hp ≠ 0 := Affine.Point.some_ne_zero _

/-- The marked point has order dividing two. -/
theorem marked_two (K : Type*) [Field K] [CharZero K] [DecidableEq K] (hp : 1 < p) :
    (2:ℤ) • marked K hp = 0 := by
  rw [show (2:ℤ) = 1+1 by decide,add_smul,one_smul,marked]
  apply Affine.Point.add_self_of_Y_eq
  simp [Affine.negY,model,curve,Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine,WeierstrassCurve.map]

variable [DecidableEq K]

/-- The action on the point group induced from a rational automorphism. -/
def action (p : ℕ) (σ : K ≃ₐ[ℚ] K) : Points K p →+ Points K p :=
  Affine.Point.map (W' := (curve p).toAffine) σ.toAlgHom

/-- An automorphism preserving the square root preserves the point. -/
theorem action_fixed (hp : 1 < p) (hl : 1 < l) {v : K}
    (hv : v^2 = (radicand p l:K)) {σ : K ≃ₐ[ℚ] K} (hσ : σ v = v) :
    action p σ (point hp hl hv) = point hp hl hv := by
  rw [action,point,Affine.Point.map_some,Affine.Point.some.injEq]
  simp [hσ]

/-- Changing the sign of the square root negates the point in its group. -/
theorem action_neg (hp : 1 < p) (hl : 1 < l) {v : K}
    (hv : v^2 = (radicand p l:K)) {σ : K ≃ₐ[ℚ] K} (hσ : σ v = -v) :
    action p σ (point hp hl hv) = -point hp hl hv := by
  rw [action,point,Affine.Point.map_some,Affine.Point.neg_some,Affine.Point.some.injEq]
  simp [hσ,Affine.negY,model,curve,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,WeierstrassCurve.toAffine]


end OddZeta.V3.Legendre

#lint+ docBlameThm
