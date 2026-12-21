module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryLocal
public import OddZeta.V3.LerchProductTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complete ordinary theorem from arithmetic actions and pure tensor rows · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset MvPolynomial
open scoped Classical


namespace Ordinary

variable {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} {E : D.Exterior W}

/-- Pure tensor data on every finite retained sublist. The rotations act on
individual complementary factors. The ordinary first-order and second-order
matrix ranks and the nonendpoint logarithmic rank are all proved here. -/
def Presentations (Q : Quadratic D) (H : Archimedean D) (X : ExteriorCoordinates E) : Prop :=
  ∀ (J : Finset Index) (S : Table J),
    ∃ (T : Rotation.Action J D) (A : Selection (matrixOne J (D.diff ∘ D.v)))
      (B : Selection (matrixTwo J D.v E.pair)),
      Products.Stages (S.classes Q A B X T (S.local_rank H T))

variable {Q : Quadratic D} {H : Archimedean D} {X : ExteriorCoordinates E}

/-- Every retained ordinary value, including the small-prime rows and the marked
tower from weight four on, is independent over the entire comparison field. -/
theorem Presentations.independent (F : Presentations Q H X)
    (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine) :
    AlgebraicIndependent comparisonField keptValue := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  let a := fun i : t => i.val.val.val
  let J := univ.image a
  have hJ : Table J := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact ⟨j.val.val.property, j.val.property⟩
  obtain ⟨T, A, B, rows⟩ := F J hJ
  have hi := hJ.entries_independent Q A B (rows.conclusion C tc)
  let f := fun i : t => (⟨a i, mem_image_of_mem a (mem_univ i)⟩ : J)
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : J => z.val) he)))
  exact hi.comp f hf

/-- Complete Lerch (1) and (2), with the two polynomial ideals and exact relative
degree for arbitrary finite sets. No local rank or independence assumption remains
in the ordinary case. The row comparisons and arithmetic actions remain explicit. -/
theorem complete (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (F : Presentations Q H X) : OrdinaryConclusion := by
  have h := F.independent C tc
  have hj := (joint_iff _).mpr ⟨Character.joint C tc, h⟩
  refine ⟨hj, ordinary_count h, ker_aeval_constants h omittedConstant (fun _ => rfl),
    ker_aeval_known hj (fun i => ?_)⟩
  rw [aeval_rename, omitted_eval]
  rfl

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
