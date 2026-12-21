module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinarySecond
public import OddZeta.V3.LerchRotationRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every retained ordinary endpoint is selected · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Boundary
open scoped Classical


/-- A basis extracted from a linearly independent family omits no member. -/
theorem Selection.surjective {I U : Type} [AddCommGroup U] [Module AlgNumbers U]
    [Fintype I] {M : I → U} (A : Selection M) (h : LinearIndependent AlgNumbers M) :
    Function.Surjective A.pick := by
  have hi : Function.Injective A.pick := fun _ _ he =>
    A.independent.injective (congrArg M he)
  have hc : Fintype.card (Fin (columnRank M)) = Fintype.card I := by
    rw [Fintype.card_fin, columnRank, finrank_span_eq_card h]
  exact ((Fintype.bijective_iff_injective_and_card A.pick).mpr ⟨hi, hc⟩).2

namespace Ordinary.Table

variable {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} {J : Finset Index}
    {E : D.Exterior W} (H : Table J) (Q : Quadratic D)
    (A : Selection (matrixOne J (D.diff ∘ D.v))) (B : Selection (matrixTwo J D.v E.pair))

include H Q in
/-- Both low matrices have full rank and no cubic is discarded on this table. -/
theorem selected_onto : Function.Surjective (selected A B) := by
  intro i
  rcases i.val.cases with hr | h | h | hc
  · exact ⟨.inl ⟨i.val, mem_filter.mpr ⟨i.property, hr⟩⟩, rfl⟩
  · let j : lowPart J 1 := ⟨i.val, mem_filter.mpr ⟨i.property, h⟩⟩
    obtain ⟨a, ha⟩ := A.surjective (H.rank_one Q) j
    refine ⟨.inr (.inl a), Subtype.ext ?_⟩
    change (A.pick a).val = i.val
    rw [ha]
  · let j : lowPart J 2 := ⟨i.val, mem_filter.mpr ⟨i.property, h⟩⟩
    obtain ⟨b, hb⟩ := B.surjective (H.rank_two Q E) j
    refine ⟨.inr (.inr b), Subtype.ext ?_⟩
    change (B.pick b).val = i.val
    rw [hb]
  · exact (H.no_cubic i hc).elim

include H Q in
/-- At conductor one no existence of primitive prime divisors or residue-field
extensions is needed for the high-order proof. -/
theorem boundary : Inputs J D where
  quadratic i _ _ _ _ := Q.conjugates i.prime
  supplied i hi _ _ h := by
    have hf := (H _ (mem_filter.mp hi).1).1
    omega

/-- The full arithmetic data for the ordinary selection theorem. -/
def classes (C : ExteriorCoordinates E) (T : Rotation.Action J D) (L : Rotation.Local J D) :
    ClassRanks J D E A B :=
  (T.arithmetic L (H.boundary Q)).toClassRanks C A B

include H Q in
/-- The finite conclusion on basis labels gives independence of the actual entries
at every single retained position, regardless of the chosen basis enumeration. -/
theorem entries_independent (h : Conclusion J D E A B) :
    AlgebraicIndependent comparisonField (entries J) := by
  have hi := ((joint_iff _).mp h.joint).2
  obtain ⟨f, hf⟩ := Function.surjective_iff_hasRightInverse.mp (H.selected_onto Q A B)
  have he : entries J ∘ selected A B ∘ f = entries J :=
    funext fun i => congrArg (entries J) (hf i)
  rw [← he]
  exact hi.comp f hf.injective

end Ordinary.Table

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
