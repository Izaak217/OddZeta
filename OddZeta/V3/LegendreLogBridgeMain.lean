module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeMatrix
public import OddZeta.V3.LegendreLogBridgeTower
public import OddZeta.V3.LegendreDependentThirdFull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

Formal tensor quotient formulas for arbitrary Legendre endpoint lists.
The finite Kummer tests act at the first-order stage. Later coefficient
families enter through scalar extensions before the elliptic tests.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

open Third Third.Dependent

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s}
open Beta Forms.Abel

variable {E : IntermediateField ℚ ℂ}

/-- The actual complementary logarithms are algebraically independent
over the full earlier coefficient field. -/
theorem Tower.complement (h : Tower E) (t : Comparison) (c : Complement g known) :
    AlgebraicIndependent E c.w := by
  apply h.corrected t (formal_independent c)
  intro a
  exact (show Submodule.span AlgNumbers {tau} ≤ known from le_sup_right)
    (pole_difference g (c.pick a))

variable [Fintype I]

/-- A complement selected among the actual pole logarithms. -/
def chosen (g : Differential s) : Complement g known :=
  Classical.choice (g.exists_complement known)

variable [∀ i, LinearOrder (J i)]

/-- Formula for a selected list of actual third-kind values. The ranks
are computed in the formal common quotient, including the full Fourier
combinations and the algebraic coefficient symmetric squares. -/
theorem selected (g : Differential s) (h : Tower E) (t : Comparison)
    (data : Tests s E (chosen g).w) {U : Type} [Fintype U] (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (formalRow g ∘ b)))) := by
  rw [← t.dimension (chosen g) b]
  exact (chosen g).geometric data h.alg h.tate (fun x hx => h.le (known_mem x hx))
    (h.complement t (chosen g)) b

/-- Full-square formula for all curves at once. The logarithmic increment
is the dimension of the original multiplicative classes modulo Λ. -/
theorem full (g : Differential s) (h : Tower E) (t : Comparison)
    (data : Tests s E (chosen g).w) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D)) =
      ↑((∑ i, Nat.choose (pointRank (D.hm i) (D.t i) + 1) 2) +
        Module.finrank AlgNumbers (Submodule.span AlgNumbers
          (Set.range (prior.mkQ ∘ poleClass g)))) := by
  rw [← t.pole_dimension g,(chosen g).full_field (ground D h.alg h.tate)
    (fun x hx => early_le E D (h.le (known_mem x hx))),← (chosen g).count]
  exact (independent_iff_trdeg _ _).mp
    (data.joint h.alg h.tate (h.complement t (chosen g)))

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
