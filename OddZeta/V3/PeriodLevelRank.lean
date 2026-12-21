module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodLevel
public import OddZeta.V3.BetaEulerComplete
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure



/-! # Relative rank and all relations at odd and even levels · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Finset Period
open scoped Classical
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {t : ∀ i, J i → ℝ}
    {B : IntermediateField ℚ ℂ}


/-- The full all-level theorem for numerical integrals. The
comparison data and the arithmetic point criterion imply both the
nonlinear and linear rank formulas and the two kernels. -/
theorem all_levels (H : Ground B q t)
    (data : ∀ N (c : Powers (Affine q J) N → B), Nonempty (Packet q t N c)) :
    Evaluated H :=
  evaluate H (independent H.level data)

/-- Enlarging the coefficient field by algebraic elements does not
destroy independence of the retained entries. -/
theorem algebraic_extension (H : Ground B q t)
    (data : ∀ N (c : Powers (Affine q J) N → B), Nonempty (Packet q t N c)) :
    AlgebraicIndependent (algebraicClosure B ℂ) (readValues q t) :=
  (all_levels H data).independent.algebraicClosure

end OddZeta.V3.LevelMotion

#lint+ docBlameThm
