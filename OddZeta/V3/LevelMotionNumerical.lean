module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionCharts
public import OddZeta.V3.LevelMotionValues

/-! # The numerical column of the relative comparisons · v3.0.0

The comparison input is a single invertible matrix for the entire
row at each endpoint. Its action on the boundary-one reference path
is evaluated by the actual integrals. The induced comparison on the
array has this numerical column and an invertible linear part.
This statement concerns the complex comparison. The dyadic orbit
is read separately by Geometry.readings.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ}

/-- Numerical input from algebraic de Rham integration on each marked
path. Both sets of entries belong to the same comparison matrix. -/
structure Evaluation (q : I → ℕ) (t : ∀ i, J i → ℝ) where
  /-- The complete comparison matrices of the relative rows. -/
  C : Charts ℂ q J
  /-- The compact differentials have the stated path integrals. -/
  first : ∀ i j r, (C.matrix i j (1,0,0)).2.1 r = (Beta.Euler.I r.val (t i j) : ℂ)
  /-- The antisymmetric residue lifts have the original pole integrals. -/
  last : ∀ i j k, (C.matrix i j (1,0,0)).2.2 k =
    Beta.Euler.J k.val.2 (t i j) (t i k.val.1)

namespace Evaluation

variable (V : Evaluation q t)

/-- The retained array is exactly the numerical column, including
all second-kind integrals and all selected rotations on the diagonal. -/
theorem column : V.C.move 1 0 = readValues q t := by
  funext a
  rcases a with ⟨i,j,r⟩ | ⟨i,b⟩
  · exact V.first i j r
  · exact V.last i b.val.1 ⟨b.val.2,b.property⟩

/-- The full comparison on the chart of marked paths. -/
theorem formula (y : Affine q J → ℂ) :
    V.C.move 1 y = readValues q t + V.C.linear y := by
  rw [V.C.affine,V.column]

/-- Every affine coordinate array can be prescribed on the complex side. -/
theorem onto (x : Affine q J → ℂ) :
    ∃ y, readValues q t + V.C.linear y = x := by
  obtain ⟨y,hy⟩ := (V.C.change 1).surjective x
  exact ⟨y,(V.formula y).symm.trans hy⟩

end Evaluation
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
