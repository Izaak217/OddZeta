module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendrePoint
public import OddZeta.V3.LegendreDuplication
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreAffineDouble · v3.0.0

The rational duplication formula computes the abscissa of actual
doubling on nonsingular affine points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open WeierstrassCurve

variable {K : Type*} [Field K] [CharZero K] {x x' : ℚ}

/-- Recognize a finite point by a rational abscissa. -/
def HasX (P : Points K p) (x : ℚ) : Prop :=
  ∃ (y : K) (h : (model K p).Nonsingular (x:K) y), P = .some (x:K) y h

/-- A finite point determines its rational abscissa uniquely. -/
theorem HasX.unique {P : Points K p} (h : HasX P x) (h' : HasX P x') : x = x' := by
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨y',hy',he⟩ := h'
  exact Rat.cast_injective (Affine.Point.some.inj he).1

/-- Recognition of a finite point whose abscissa is written differently. -/
theorem hasX_some {a b : K} (h : (model K p).Nonsingular a b) (he : a = (x:K)) :
    HasX (Affine.Point.some a b h) x := by
  subst a
  exact ⟨b,h,rfl⟩

/-- The numerator in the Weierstrass duplication formula. -/
theorem duplication_num (K : Type*) [Field K] [CharZero K] (p : ℕ) (x : ℚ) :
    (x:K)^4 - (model K p).b₄ * (x:K)^2 - 2*(model K p).b₆*(x:K) - (model K p).b₈ =
      (((x^2-parameter p)^2:ℚ):K) := by
  simp [model,curve,Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine,WeierstrassCurve.map,b₄,b₆,b₈,sq]
  ring

/-- The denominator in the Weierstrass duplication formula. -/
theorem duplication_den (K : Type*) [Field K] [CharZero K] (p : ℕ) (x : ℚ) :
    4*(x:K)^3 + (model K p).b₂ * (x:K)^2 + 2*(model K p).b₄*(x:K) + (model K p).b₆ =
      ((4*cubic p x:ℚ):K) := by
  simp [model,curve,Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine,WeierstrassCurve.map,b₂,b₄,b₆,cubic]
  ring

/-- The rational duplication map computes actual group doubling.
A nonzero cubic value guarantees that the double is finite. -/
theorem HasX.double [DecidableEq K] {P : Points K p} (h : HasX P x)
    (hc : cubic p x ≠ 0) : HasX ((2:ℕ) • P) (twiceX p x) := by
  obtain ⟨y,hy,rfl⟩ := h
  have hneg : y ≠ (model K p).negY (x:K) y := by
    rw [ne_eq,← Affine.den_duplication_eq_zero_iff hy.1,duplication_den]
    exact Rat.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hc)
  rw [two_smul,Affine.Point.add_self_of_Y_ne hneg]
  apply hasX_some
  rw [Affine.addX_self_of_Y_ne hy.1 hneg,duplication_num,duplication_den,
    twiceX,Rat.cast_div]


end OddZeta.V3.Legendre

#lint+ docBlameThm
