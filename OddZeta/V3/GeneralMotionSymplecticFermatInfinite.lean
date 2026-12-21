module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatTest
public import OddZeta.V3.GeneralMotionSymplecticFermatPolynomial

/-! # Arbitrary subfamilies over the complete Gamma and beta field · v3.0.0

Choose the common denominator and finitely many new coordinates
first. The compact genera and coefficient theory are local to each
such finite test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

variable {A : Type*} {x : A → ℂ}

/-- Every finite subset at every common level has a suitable tower. -/
def Tested (B : IntermediateField ℚ ℂ) (x : A → ℂ) : Prop :=
  ∀ (s : Set A), s.Finite → ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    Nonempty (Test B n fun i : s => x i)

/-- The whole family is independent over all rational complete
periods, without any common ambient group for distinct tests. -/
theorem Tested.independent (D : Tested B x) (hp : (Real.pi : ℂ) ∈ B) :
    AlgebraicIndependent (allPeriods B) x := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  apply global_independent
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨X⟩ := D s hs n hn
  exact X.independent hn hp

/-- Append any previously established independent subfamily of the
old complete coefficient field. Only membership in the common field
is needed, so polynomial changes of the old basis are allowed. -/
theorem Tested.joint {I : Type*} {y : I → ℂ} (D : Tested B x) (hp : (Real.pi : ℂ) ∈ B)
    (old : AlgebraicIndependent AlgNumbers y) (hy : ∀ i, y i ∈ allPeriods B) :
    AlgebraicIndependent AlgNumbers (Sum.elim x y) := by
  have ho : AlgebraicIndependent ℚ y :=
    old.restrictScalars (algebraMap ℚ AlgNumbers).injective
  have h : AlgebraicIndependent ℚ (Sum.elim x y) := by
    apply ho.sumElim_of_tower _ (D.independent hp)
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hy i⟩,rfl⟩
  exact h.algebraicClosure

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
