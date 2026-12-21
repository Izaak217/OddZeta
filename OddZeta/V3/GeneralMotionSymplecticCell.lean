module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSpread
public import OddZeta.V3.PeriodFibre

/-! # The free coordinates on a compact comparison cell · v3.0.0

The compact charts are read by ordinary polynomial words on the
whole cell, with the multiplier in the old field. Clearing the
padding therefore takes place in the old field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical
open GeneralMotion (Regular PolynomialMap)
open Period (Powers moments)

variable {D V₀ C U F : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    [Fintype U] [Field F] [Algebra F ℂ] {degree : D → ℕ}
    {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} {N : ℕ} {x : U → ℂ}

/-- A free comparison cell and polynomial expressions for all compact
moments up to the indicated degree in its fixed-multiplier fibre. -/
structure Cell (R : Words ℚ V₀ degree) (S₀ : Set (End ℚ V₀))
    (F : Type) [Field F] [Algebra F ℂ] (N : ℕ) (x : U → ℂ) where
  /-- Realization of compact homology over the complex numbers. -/
  V : Type
  /-- Additive structure. -/
  [addV : AddCommGroup V]
  /-- Complex structure. -/
  [modV : Module ℂ V]
  /-- Marked matrix polynomials. -/
  W : Words ℂ V degree
  /-- The comparison cell with fixed multiplier. -/
  Ω : Set (End ℂ V)
  /-- Comparison of rational compact points and complex scalar translates. -/
  spread : Spread R S₀ W Ω
  /-- The actual comparison matrix. -/
  base : End ℂ V
  /-- Rank condition at the comparison matrix. -/
  inside : base ∈ Ω
  /-- The free entries of the comparison cell. -/
  coords : End ℂ V → U → ℂ
  /-- At the distinguished matrix these are the numbers being studied. -/
  marked : coords base = x
  /-- The free entries on the *whole* cell form a dense family. -/
  dense : ∀ f : (U → ℂ) → ℂ, Regular f → (∀ m ∈ Ω, f (coords m) = 0) → ∀ y, f y = 0
  /-- The multiplier belongs to the old field. -/
  δ : F
  /-- Nondegenerate multiplier. -/
  nonzero : δ ≠ 0
  /-- This value is constant on the comparison cell. -/
  multiplier : ∀ m ∈ Ω, W.mu m = algebraMap F ℂ δ
  /-- Polynomial expansion in the raw matrix entries. -/
  coeff : Powers U N → D → F
  /-- Simultaneous expansion of the compact moments on the whole cell. -/
  formula : ∀ m ∈ Ω, ∀ i, (∑ d, coeff i d • W.word d m) = moments N (coords m) i

attribute [instance] Cell.addV Cell.modV

namespace Cell

variable (X : Cell R S₀ F N x) (E : Frame R S₀ C)

/-- Coordinates of the unpadded moment on the marked quotient basis. -/
def expansion (k : Powers U N) (i : C) : F :=
  ∑ d, X.coeff k d / X.δ ^ pad degree d * (E.project d i : F)

/-- Removing the known multiplier recovers the unpadded moments.
Only an old-field division is used. -/
theorem recover [CharZero F] [Fintype C] (m : End ℂ X.V) (hm : m ∈ X.Ω) (k : Powers U N) :
    (∑ i, X.expansion E k i • E.reduced X.W m i) = moments N (X.coords m) k := by
  rw [← X.formula m hm k]
  simp only [expansion,Algebra.smul_def,map_sum,map_mul,map_ratCast,map_div₀,map_pow,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [mul_assoc,← Finset.mul_sum,E.reconstruct X.spread m hm,Words.padded,
    X.multiplier m hm]
  have hδ := (map_ne_zero_iff _ (algebraMap F ℂ).injective).mpr X.nonzero
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hδ)]

/-- The same identity holds at the given comparison matrix. -/
theorem at_base [CharZero F] [Fintype C] (k : Powers U N) :
    (∑ i, X.expansion E k i • E.reduced X.W X.base i) = moments N x k := by
  rw [X.recover E X.base X.inside,X.marked]

end Cell
end OddZeta.V3.Symplectic

#lint+ docBlameThm
