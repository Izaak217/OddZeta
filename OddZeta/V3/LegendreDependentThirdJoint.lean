module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The elliptic comparison over the enlarged field implies that any
independent extra family remains independent over the full ordinary field.
This also gives joint independence with the third-kind triangle.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {E : IntermediateField ℚ ℂ} {W : Type} {w : W → ℂ}

open Period Elliptic

/-- Exchange the extra family and the entire ordinary field by first
using the selected ordinary list, which generates that same field. -/
theorem Tests.persist (t : Tests s E w) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) (hw : AlgebraicIndependent E w) :
    AlgebraicIndependent (ordinaryBase E D) w := by
  rw [base_eq s hE]
  let D' := D.restrict s.S
  have h : AlgebraicIndependent E (Sum.elim D'.ordinary w) := by
    apply hw.sumElim_of_tower _ (D'.ordinary_independent (t.compare hE hT))
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨w a,IntermediateField.subset_adjoin E _ ⟨a,rfl⟩⟩,rfl⟩
  have hh : AlgebraicIndependent E (Sum.elim w D'.ordinary) := by
    have he : Sum.elim w D'.ordinary = Sum.elim D'.ordinary w ∘ Equiv.sumComm _ _ := by
      funext i
      cases i <;> rfl
    rw [he]
    exact h.comp _ (Equiv.sumComm _ _).injective
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hh).2

/-- Joint independence follows by the two tower steps. The arithmetic
input for the extra classes concerns only the early coefficient field. -/
theorem Tests.joint (t : Tests s E w) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) (hw : AlgebraicIndependent E w) :
    AlgebraicIndependent (ordinaryBase E D) (generators s w) := by
  apply (t.persist hE hT hw).sumElim_of_tower _ (t.triangle hE hT)
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨w a,IntermediateField.subset_adjoin (ordinaryBase E D) _ ⟨a,rfl⟩⟩,rfl⟩

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
