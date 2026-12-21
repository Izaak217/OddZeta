module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.BilinearMap

/-! # The geometric point criterion and morphisms out of a factor · v3.0.0

The input is a rational endomorphism space and its action on the
rationalized group of geometric points. Passing to arbitrary targets
uses adjunction on points and the positive form in a faithful analytic
representation. Injectivity is tested only at the chosen source point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open Module

/-- Rational geometric endomorphisms and their action modulo torsion. -/
structure Variety where
  /-- The endomorphism algebra as a rational vector space. -/
  E : Type
  /-- Addition of endomorphisms. -/
  [addE : AddCommGroup E]
  /-- Rational coefficients. -/
  [modE : Module ℚ E]
  /-- Geometric points tensored with the rationals. -/
  V : Type
  /-- The group law on rationalized points. -/
  [addV : AddCommGroup V]
  /-- Rational coefficients on points. -/
  [modV : Module ℚ V]
  /-- Evaluation of a rational geometric endomorphism on points. -/
  act : E →ₗ[ℚ] End ℚ V

attribute [instance] Variety.addE Variety.modE Variety.addV Variety.modV

namespace Variety

variable (A : Variety)

/-- The evaluation map at a fixed point. -/
def evaluate (v : A.V) : A.E →ₗ[ℚ] A.V := A.act.flip v

/-- The injectivity condition on all geometric endomorphisms. -/
def Free (v : A.V) := Function.Injective (A.evaluate v)

/-- Equivalent test by the vanishing of a single evaluation. -/
theorem free_iff (v : A.V) : A.Free v ↔ ∀ e, A.act e v = 0 → e = 0 := by
  rw [Free,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rfl

/-- An independent evaluation on a basis is sufficient for the point criterion. -/
theorem free_basis {I : Type} [Fintype I] (b : Basis I ℚ A.E) {v : A.V}
    (h : LinearIndependent ℚ (fun i => A.act (b i) v)) : A.Free v := by
  apply (A.free_iff v).mpr
  intro e he
  have hs : ∑ i, b.repr e i • A.act (b i) v = 0 := by
    change ∑ i, b.repr e i • A.evaluate v (b i) = 0
    have hh := congrArg (A.evaluate v) (b.sum_repr e)
    simp only [map_sum,map_smul] at hh
    exact hh.trans he
  have hz := Fintype.linearIndependent_iff.mp h _ hs
  exact b.repr.injective (by ext i; simpa using hz i)

end Variety

/-- A space of rational morphisms, with the polarization adjoint
on points and compatible analytic realization at the origin. -/
structure Arrows (A B : Variety) where
  /-- Morphisms from the first variety to the second. -/
  F : Type
  /-- Addition of morphisms. -/
  [add : AddCommGroup F]
  /-- Rational coefficients. -/
  [mod : Module ℚ F]
  /-- Evaluation on geometric points. -/
  act : F →ₗ[ℚ] A.V →ₗ[ℚ] B.V
  /-- Evaluation of the polarization adjoint. -/
  back : F → B.V →ₗ[ℚ] A.V
  /-- The composite of a morphism with its adjoint. -/
  square : F → A.E
  /-- The composite acts on points by the indicated composition. -/
  compose : ∀ f v, A.act (square f) v = back f (act f v)
  /-- The source analytic tangent space. -/
  T : Type
  /-- The target with its norm from the polarization. -/
  Y : Type
  /-- The norm of the target is definite. -/
  [norm : NormedAddCommGroup Y]
  /-- The analytic action of morphisms on tangent vectors. -/
  analytic : F → T → Y
  /-- The analytic representation is faithful. -/
  faithful : ∀ f, (∀ t, analytic f t = 0) → f = 0
  /-- Real part of the source form applied to the image under an endomorphism. -/
  pairing : T → A.E →ₗ[ℚ] ℝ
  /-- Polarization adjunction on analytic tangent vectors. -/
  adjoint : ∀ f t, ‖analytic f t‖^2 = pairing t (square f)

attribute [instance] Arrows.add Arrows.mod Arrows.norm

namespace Arrows

variable {A B : Variety} (L : Arrows A B)

/-- A nonzero morphism has a nonzero composite with its adjoint. -/
theorem square_zero {f : L.F} (h : L.square f = 0) : f = 0 := by
  apply L.faithful
  intro t
  have ht := L.adjoint f t
  rw [h,map_zero] at ht
  apply norm_eq_zero.mp
  by_contra h0
  exact pow_ne_zero 2 h0 ht

/-- The point criterion detects all rational homomorphisms to any polarized target. -/
theorem detect {v : A.V} (hv : A.Free v) {f : L.F} (hf : L.act f v = 0) : f = 0 := by
  apply L.square_zero
  apply (A.free_iff v).mp hv
  rw [L.compose,hf,map_zero]

end Arrows

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
