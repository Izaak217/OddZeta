module

import Batteries.Tactic.Lint
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreCurve · v3.0.0

The monic model with parameter 1/p, its discriminant and j-invariant,
and the rational data of the points before choosing square roots.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


/-- The parameter m of the Legendre cubic. -/
def parameter (p : ℕ) : ℚ := (p:ℚ)⁻¹

/-- The model Y² = X(X−1)(X−m) in Weierstrass coordinates. -/
def curve (p : ℕ) : WeierstrassCurve ℚ :=
  ⟨0,-(1+parameter p),0,parameter p,0⟩

/-- Right side of the scaled monic equation. -/
def cubic (p : ℕ) (x : ℚ) : ℚ := x * (x-1) * (x-parameter p)

/-- The unscaled coordinate t = 1/l. -/
def argument (l : ℕ) : ℚ := (l:ℚ)⁻¹

/-- Rational value under the square root of the unscaled ordinate. -/
def radicand (p l : ℕ) : ℚ :=
  ((l:ℚ)-1)*((p:ℚ)*l-1) / ((p:ℚ)*l^3)

/-- Abscissa X = m t on the scaled model. -/
def abscissa (p l : ℕ) : ℚ := ((p:ℚ)*l)⁻¹

/-- Explicit rational j-invariant. -/
def invariant (p : ℕ) : ℚ :=
  256*((p:ℚ)^2-p+1)^3 / ((p:ℚ)^2*((p:ℚ)-1)^2)

/-- The monic scaling preserves the original equation. -/
theorem scaling (p : ℕ) (t : ℚ) :
    cubic p (parameter p * t) =
      parameter p ^ 2 * (t * (1-t) * (1-parameter p*t)) := by
  unfold cubic
  ring

/-- Evaluation of the unscaled cubic at the chosen argument. -/
theorem radicand_eq (hp : 0 < p) (hl : 0 < l) :
    radicand p l = argument l * (1-argument l) * (1-parameter p*argument l) := by
  unfold radicand argument parameter
  field_simp

/-- Positivity makes the real square-root branch unambiguous. -/
theorem radicand_pos (hp : 1 < p) (hl : 1 < l) : 0 < radicand p l := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hl' : (1:ℚ) < l := by exact_mod_cast hl
  exact div_pos (mul_pos (sub_pos.mpr hl') (sub_pos.mpr (one_lt_mul_of_lt_of_le hp' hl'.le)))
    (by positivity)

/-- The two abscissae differ by m. -/
theorem abscissa_eq (p l : ℕ) : abscissa p l = parameter p * argument l := by
  simp [abscissa,parameter,argument,mul_comm]

/-- Rational identity for the scaled ordinate. -/
theorem cubic_abscissa (hp : 0 < p) (hl : 0 < l) :
    cubic p (abscissa p l) = parameter p ^ 2 * radicand p l := by
  rw [abscissa_eq,scaling,radicand_eq hp hl]

/-- Explicit discriminant of the scaled Weierstrass model. -/
theorem discriminant (p : ℕ) :
    (curve p).Δ = 16 * parameter p ^ 2 * (1 - parameter p)^2 := by
  unfold curve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

/-- The classical c₄ coefficient in the chosen model. -/
theorem c4 (p : ℕ) : (curve p).c₄ = 16 * (1 - parameter p + parameter p ^ 2) := by
  unfold curve WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
  ring

/-- The family is smooth at every parameter p > 1. -/
theorem elliptic (hp : 1 < p) : (curve p).IsElliptic := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [discriminant]
  unfold parameter
  have h := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  positivity

/-- The j-invariant here is Mathlib's invariant of the actual model. -/
theorem j_eq (hp : 1 < p) :
    letI := elliptic hp
    (curve p).j = invariant p := by
  let := elliptic hp
  rw [WeierstrassCurve.j_eq,discriminant,c4]
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have h := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  have h' := sub_pos.mpr hp'
  unfold parameter invariant
  field_simp
  ring


end OddZeta.V3.Legendre

#lint+ docBlameThm
