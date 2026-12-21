module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticExpansion
public import OddZeta.V3.PeriodOldRow

/-! # A single fixed line for both new comparisons · v3.0.0

Compact evaluation is first transferred to the rational quotient.
The old row carries the resulting coefficients. One tensor and one
fixed-line test then read off every coefficient in the rectangle.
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

open Period (Cyclic OldRow PairClosed)

variable {Γ K Y : Type} [Group Γ] [Field K] [Fintype Y] [Fintype C]
    {T : RowTheory Γ K} {u : Γ → C → K} {v : Γ → Y → K} {y : Y → ℂ}

/-- Detect a compact polynomial against a finite second row, in the same
fixed-line comparison. Both parities are already part of the compact row. -/
theorem Cell.detect [CharZero F] (X : Cell R S₀ F N x) (E : Frame R S₀ C)
    (fixed : T.FixedLine) (pair : PairClosed T)
    {c : Powers U N × Y → F} (old : OldRow T (X.expandPair E c))
    (pure : T.presented C u (E.reduced X.W X.base)) (relative : T.presented Y v y)
    (joint : ∀ H : Subgroup Γ, H.index ≠ 0 →
      Cyclic H (fun g (j : old.B × C × Y) => old.r g j.1 * (u g j.2.1 * v g j.2.2)))
    (hc : (∑ j, c j • (moments N x j.1 * y j.2)) = 0) : ∀ j, c j = 0 := by
  apply X.expandPair_injective E c
  apply old.detect fixed pair (pair C Y _ _ _ _ pure relative) joint
  exact (X.expandPair_sum E c y).trans hc
end OddZeta.V3.Symplectic

#lint+ docBlameThm
