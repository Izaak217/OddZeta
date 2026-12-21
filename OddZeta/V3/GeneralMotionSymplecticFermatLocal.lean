module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatInfinite
public import OddZeta.V3.GeneralMotionSymplecticFermatPullback

/-! # Local tests with finite old support · v3.0.0

The algebraic coefficient list, denominator and finite new family
are fixed before selecting an admissible triangular system. Thus no
field of definition common to all old periods is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

variable {A : Type*} {x : A → ℂ}

/-- One test for the prescribed family and any finite old list. The
auxiliary triangular field need not equal or contain the global field. -/
def LocalTests (B : IntermediateField ℚ ℂ) (x : A → ℂ) : Prop :=
  ∀ (s : Set A), s.Finite → ∀ (N : ℕ) [NeZero N], 2 ≤ N →
    ∀ t : Finset ℂ, (t : Set ℂ) ⊆ B →
      ∃ L : IntermediateField ℚ ℂ, (t : Set ℂ) ⊆ L ∧ (Real.pi : ℂ) ∈ L ∧
        Nonempty (Test L N fun i : s => x i)

/-- Complete periods and all old coefficients are allowed together
in any relation. Both old and new data can vary across finite tests. -/
theorem LocalTests.independent (D : LocalTests B x) :
    AlgebraicIndependent (allPeriods B) x := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  apply global_independent
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  apply pullback
  intro t ht
  obtain ⟨L,hL,hp,⟨X⟩⟩ := D s hs n hn t ht
  exact ⟨L,hL,X.independent hn hp⟩

/-- The field can further be enlarged by arbitrary algebraic elements
once the finite comparisons have been made. -/
theorem LocalTests.closure (D : LocalTests B x) :
    AlgebraicIndependent (algebraicClosure (allPeriods B) ℂ) x :=
  D.independent.algebraicClosure

/-- Any earlier independent values algebraic over the complete
coefficient field can be taken alongside the whole new family. -/
theorem LocalTests.joint {I : Type*} {y : I → ℂ} (D : LocalTests B x)
    (old : AlgebraicIndependent AlgNumbers y) (hy : ∀ i, IsAlgebraic (allPeriods B) (y i)) :
    AlgebraicIndependent AlgNumbers (Sum.elim x y) := by
  have ho : AlgebraicIndependent ℚ y :=
    old.restrictScalars (algebraMap ℚ AlgNumbers).injective
  have h : AlgebraicIndependent ℚ (Sum.elim x y) := by
    apply ho.sumElim_of_tower _ D.closure
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,mem_algebraicClosure_iff.mpr (hy i)⟩,rfl⟩
  exact h.algebraicClosure

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
