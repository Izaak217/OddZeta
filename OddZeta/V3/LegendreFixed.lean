module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreExplicit
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreFixed · v3.0.0

A finite extension fixing all chosen endpoints in the geometric group.
This number field lies inside the chosen algebraic closure of the rationals.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open IntermediateField
open scoped Classical

/-- The selected positive algebraic root at index i of the infinite sequence. -/
def chosenRoot (hp : 1 < p) (i : ℕ) : Numbers :=
  (sequence_sparse hp).roots hp i

/-- The corresponding marked displacement in the geometric point group. -/
def chosenPath (hp : 1 < p) (i : ℕ) : Points Numbers p :=
  (sequence_sparse hp).paths hp ((sequence_sparse hp).roots_sq hp) i

/-- Geometric independence of the chosen paths, before scalar extension. -/
theorem chosen_independent (hp : p.Prime) (hp' : 2 < p) :
    LinearIndependent ℤ (chosenPath hp.one_lt) :=
  independent_iff.mp ((sequence_sparse hp.one_lt).real_paths hp.one_lt
    (hp.odd_of_ne_two hp'.ne') (sequence_mod _))

/-- The marked endpoint is rational. -/
theorem action_marked (hp : 1 < p) (σ : Numbers ≃ₐ[ℚ] Numbers) :
    action p σ (marked Numbers hp) = marked Numbers hp := by
  rw [action,marked,WeierstrassCurve.Affine.Point.map_some,
    WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨map_zero _,map_zero _⟩

/-- Every automorphism fixing the chosen ordinate fixes its path displacement. -/
theorem action_chosen (hp : 1 < p) (i : ℕ) {σ : Numbers ≃ₐ[ℚ] Numbers}
    (he : σ (chosenRoot hp i) = chosenRoot hp i) :
    action p σ (chosenPath hp i) = chosenPath hp i := by
  rw [chosenPath,Sparse.paths,map_sub,action_marked,Sparse.points]
  unfold chosenRoot at he
  rw [action_fixed hp _ ((sequence_sparse hp).roots_sq hp i) he]

variable {I : Type} {J : I → Type} {p : I → ℕ}

/-- The common field obtained by adjoining a finite list of selected
roots from each of the finitely many curves. -/
def rootField (hp : ∀ i, (p i).Prime) (f : ∀ i, J i → ℕ) :
    IntermediateField ℚ Numbers :=
  adjoin ℚ (Set.range (fun j : Σ i, J i => chosenRoot (hp j.1).one_lt (f j.1 j.2)))

/-- The common field is a finite extension without any disjointness
hypothesis between different curves. -/
theorem rootField_finite [Finite I] [∀ i, Finite (J i)]
    (hp : ∀ i, (p i).Prime) (f : ∀ i, J i → ℕ) :
    FiniteDimensional ℚ (rootField hp f) := by
  unfold rootField
  exact finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)

/-- Any arithmetic action over the common field fixes every selected
root in every curve. -/
theorem rootField_fixed {hp : ∀ i, (p i).Prime} {f : ∀ i, J i → ℕ}
    {σ : Numbers ≃ₐ[ℚ] Numbers} (hσ : ∀ z ∈ rootField hp f, σ z = z)
    (i : I) (j : J i) :
    σ (chosenRoot (hp i).one_lt (f i j)) = chosenRoot (hp i).one_lt (f i j) :=
  hσ _ (subset_adjoin ℚ _ ⟨⟨i,j⟩,rfl⟩)


end OddZeta.V3.Legendre

#lint+ docBlameThm
