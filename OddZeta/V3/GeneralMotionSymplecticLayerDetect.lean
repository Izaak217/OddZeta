module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticLayer
public import OddZeta.V3.GeneralMotionSymplecticBox

/-! # One-layer independence over any supported field · v3.0.0

The arithmetic profile belongs to the one old row chosen for the
actual expanded coefficients. The new geometry is chosen separately.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp Perfect)
open GeneralMotion (Arithmetic Marking)
open Period (OldRow Powers Cyclic PairClosed moments)
open scoped Classical

variable {Γ K A B : Type} [Group Γ] [Field K] {g h : ℕ}
    {T : RowTheory Γ K} {H H' : Subgroup Γ} {r : Γ → B → K}

variable {U I J F : Type} [Fintype U] [Fintype I] [LinearOrder J] [Fintype J]
    [Field F] [Algebra F ℂ] [Algebra ℚ_[2] K] [CharZero K]
    {x : U → ℂ} {y : Affine I J → ℂ} {n : ℕ}

variable [IsAlgClosed K] [CharZero F]

namespace Layer

variable (X : Layer T F g x y n)

include X in
/-- One fixed-line test detects all coefficients in the rectangle. -/
theorem detect (old : Supports T F g) (fixed : T.FixedLine)
    (c : Powers U n × Powers (Affine I J) n → F)
    (hc : (∑ j, c j • (moments n x j.1 * moments n y j.2)) = 0) :
    ∀ j, c j = 0 := by
  obtain ⟨row,hrow⟩ := old _ (X.cell.expandPair X.E c)
  exact X.cell.detect X.E fixed X.pair row X.pure X.relative
    (X.cyclic hrow row.cyclic) hc

end Layer

/-- Every new compact and retained relative coordinate is independent
over the supported field. Fixed lines enter only at this last step. -/
theorem Supports.independent (old : Supports T F g) (fixed : T.FixedLine)
    (each : ∀ n, Nonempty (Layer T F g x y n)) :
    AlgebraicIndependent F (Sum.elim x y) := by
  let : Infinite F := Infinite.of_injective (algebraMap ℚ F) (algebraMap ℚ F).injective
  apply of_pair_moments
  intro n
  rw [Fintype.linearIndependent_iff]
  obtain ⟨X⟩ := each n
  exact X.detect old fixed
end OddZeta.V3.Symplectic

#lint+ docBlameThm
