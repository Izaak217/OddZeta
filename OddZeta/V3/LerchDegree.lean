module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBenchmark
public import OddZeta.V3.LerchRelations
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Relative independence and the transcendence degree of a selected list · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open IntermediateField

/-- Adjoining the benchmark in one step over ℚ or over the algebraic numbers
gives the very same subfield of ℂ. -/
theorem comparisonField_eq :
    comparisonField = (adjoin AlgNumbers (Set.range Character.values)).restrictScalars ℚ := by
  rw [restrictScalars_adjoin]
  rfl

/-- The relative test is exactly joint independence with the benchmark,
once the benchmark part has been proved. -/
theorem joint_iff {ι : Type*} (x : ι → ℂ) :
    AlgebraicIndependent AlgNumbers (Sum.elim x Character.values) ↔
      AlgebraicIndependent AlgNumbers Character.values ∧
      AlgebraicIndependent comparisonField x := by
  rw [AlgebraicIndependent.sumElim_iff, comparisonField_eq]
  exact and_congr_right fun _ => IntermediateField.algebraicIndependent_adjoin_iff.symm

variable {K E I J : Type} [Field K] [Field E] [Algebra K E]
    {x : J → E} {y : I → E}

/-- The independent coordinates form a transcendence basis of their generated field. -/
theorem trdeg_adjoin_independent (hx : AlgebraicIndependent K x) :
    Algebra.trdeg K (adjoin K (Set.range x)) = Cardinal.mk J := by
  let L := adjoin K (Set.range x)
  let z : J → L := fun j => ⟨x j, subset_adjoin K _ ⟨j, rfl⟩⟩
  have hz : AlgebraicIndependent K z := AlgebraicIndependent.of_comp L.val hx
  have ht : adjoin K (Set.range z) = ⊤ := by
    apply lift_injective L
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have hb : IsTranscendenceBasis K z := by
    rw [hz.isTranscendenceBasis_iff_isAlgebraic,
      ← IntermediateField.isAlgebraic_adjoin_iff_top, ht]
    infer_instance
  exact hb.cardinalMk_eq_trdeg.symm

/-- Field generation is unchanged by adjoining extra known entries. -/
theorem adjoin_known (hy : ∀ i, y i ∈ adjoin K (Set.range x)) :
    adjoin K (Set.range (Sum.elim y x)) = adjoin K (Set.range x) := by
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro _ ⟨i | j, rfl⟩
    · exact hy i
    · exact subset_adjoin K _ ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact subset_adjoin K _ ⟨.inr j, rfl⟩

/-- Finite rank count including the redundant entries. -/
theorem trdeg_adjoin_known [Fintype J] (hx : AlgebraicIndependent K x)
    (hy : ∀ i, y i ∈ adjoin K (Set.range x)) :
    Algebra.trdeg K (adjoin K (Set.range (Sum.elim y x))) = Fintype.card J := by
  rw [adjoin_known hy, trdeg_adjoin_independent hx, Cardinal.mk_fintype]

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
