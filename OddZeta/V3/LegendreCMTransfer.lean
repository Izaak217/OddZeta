module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentRank
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreCMTransfer · v3.0.0

Algebraic changes of a common coefficient family without extending
the geometric realization requirements.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Beta Cardinal

namespace Shared

variable {A C : Type} {B : IntermediateField ℚ ℂ} {x y : A → ℂ}

/-- If one finite independent list is algebraic over the field generated
by another list of the same length, the latter is independent too. -/
theorem transfer [Finite A] (hx : AlgebraicIndependent B x)
    (h : ∀ a, IsAlgebraic (generated B y) (x a)) :
    AlgebraicIndependent B y := by
  let V := generated B y
  let U := algebraicClosure V ℂ
  have : IsScalarTower B U ℂ := .of_algebraMap_eq fun _ => rfl
  let z : A → U := fun a => ⟨x a,mem_algebraicClosure_iff.mpr (h a)⟩
  have hz : AlgebraicIndependent B z :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B U ℂ) hx
  rw [independent_iff_trdeg]
  apply le_antisymm (generated_bound B y)
  have hle := hz.cardinalMk_le_trdeg
  rw [← trdeg_add_eq B V,trdeg_eq_zero_iff.mpr
    (show Algebra.IsAlgebraic V U from inferInstance),add_zero] at hle
  exact hle

/-- Independence over one coefficient family descends to any family
algebraic over it. This allows the geometric tests to stay over the
solvable coefficient family given by the actual CM path integrals. -/
theorem tower {z : C → ℂ} (hz : AlgebraicIndependent (generated B x) z)
    (h : ∀ a, IsAlgebraic (generated B x) (y a)) :
    AlgebraicIndependent (generated B y) z := by
  let V := generated B x
  let U := (algebraicClosure V ℂ).restrictScalars B
  let W := generated B y
  have hle : W ≤ U := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact mem_algebraicClosure_iff.mpr (h a)
  let : Algebra W U := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower W U ℂ := .of_algebraMap_eq fun _ => rfl
  have hu : AlgebraicIndependent U z := hz.algebraicClosure
  exact hu.restrictScalars (algebraMap W U).injective

end Shared


end OddZeta.V3.Legendre

#lint+ docBlameThm
