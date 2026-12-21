module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveComplete
public import OddZeta.V3.LerchBoundaryActual
public import OddZeta.V3.LerchRotationActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic rank of all primitive Lerch twists over the canonical bracket tensor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {V P W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {D : Places V P} {J : Finset Index} {E : D.Exterior W}
    {A : Selection (matrixOne J (D.diff ∘ D.v))}
    {B : Selection (matrixTwo J D.v E.pair)}

/-- Interior rank for all prime radicals under the universal extension property.
The action, the rotations, their arithmetic rank, and every required place are
constructed in the proof. -/
theorem actual_local (U : Universal D.v) (J : Finset Index) : Rotation.Local J D := by
  let T := Rotation.action (D := D) U J
  intro I hI x hx hJ hn k hk q hq e he
  exact local_all (D := Rotation.restrict D) (Universal.archimedean (D := Rotation.restrict D) U)
    T (supply U.finite J) x hx hJ hn k hk q hq e he

/-- The two arithmetic rank statements used at every weight. Only the elementary
abelian subspace is needed for the projection. -/
def actualRanks (U : Universal D.v) (J : Finset Index) : ArithmeticRanks J (Rotation.restrict D) :=
  let T := Rotation.action (D := D) U J
  { U := Nat.Primes × Module.Dual ℂ V
    project := T.project
    abelian := T.project_zero
    rotation := T.rank (actual_local U J)
    boundary := fun x hx hJ he hs _ _ hk _ hp ↦
      Boundary.actual_rank (D := Rotation.restrict D) U x hx hJ he hs hk hp }

/-- Restricting the supporting abelian space leaves the exterior data unchanged. -/
def actualExterior (E : D.Exterior W) : (Rotation.restrict D).Exterior W :=
  ⟨E.pair,E.alternating,E.test,E.pure⟩

/-- The same alternating coordinates are valid after the restriction. -/
def actualCoordinates (Z : ExteriorCoordinates E) : ExteriorCoordinates (actualExterior E) :=
  ⟨Z.T,Z.coord,Z.injective,Z.test,Z.paired,Z.algebraic⟩

/-- Every primitive class rank, including both low-order matrices, follows
from the canonical tensor and the chosen exterior coordinates. -/
def actualClasses (U : Universal D.v) (Z : ExteriorCoordinates E)
    (A : Selection (matrixOne J (D.diff ∘ D.v))) (B : Selection (matrixTwo J D.v E.pair)) :
    ClassRanks J (Rotation.restrict D) (actualExterior E) A B :=
  (actualRanks U J).toClassRanks (actualCoordinates Z) A B

/-- Full joint conclusion on the original set of variables. No independent
assumption about a prime action, a valuation orbit or an arithmetic rank remains. -/
theorem actual_conclusion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (U : Universal D.v) (Z : ExteriorCoordinates E)
    (rows : Products.Stages (actualClasses U Z A B)) : Conclusion J D E A B := by
  have hi := rows.independent
  exact ⟨(joint_iff _).mpr ⟨Character.joint C tc, hi⟩,
    trdeg_entries A B (D.kernel J) (E.kernel J) hi,
    relations_entries A B (D.kernel J) (E.kernel J) hi⟩

/-- All nontrivial primitive conductors, the dyadic exception and both low
orders in a single equivalence for the actual numerical family. -/
theorem actual_criterion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (U : Universal D.v) (Z : ExteriorCoordinates E)
    (rows : Products.Stages (actualClasses U Z A B)) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) :=
  (actual_conclusion C tc U Z rows).joint_criterion

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
