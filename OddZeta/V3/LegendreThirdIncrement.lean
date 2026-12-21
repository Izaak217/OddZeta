module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFinal

/-! # Third-kind increment over the ordinary field · v3.0.1 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third

open Forms Beta
open scoped Classical

variable {I L : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    {B : IntermediateField ℚ ℂ} {D : Samples J}

/-- The ground field after adjoining all ordinary entries on all curves. -/
abbrev base (B : IntermediateField ℚ ℂ) (D : Samples J) :=
  generated B D.ordinary

/-- Retain one integral for each unordered pair in the prescribed set. -/
def chosen (D : Samples J) (S : Set (Pair J)) (a : S) : ℂ :=
  value D (upper a.val)

/-- The selected third-kind readings are independent over all first- and
second-kind readings. No extra Gamma entries have to be counted here. -/
theorem chosen_independent (hi : AlgebraicIndependent B D.numbers) (S : Set (Pair J)) :
    AlgebraicIndependent (base B D) (chosen D S) := by
  have h := hi.comp _ (split J).symm.injective
  rw [← split_value] at h
  have h' := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp
      (show AlgebraicIndependent B (Sum.elim (value D ∘ upper) D.ordinary) by
        have he : Sum.elim (value D ∘ upper) D.ordinary =
            Sum.elim D.ordinary (value D ∘ upper) ∘ (Equiv.sumComm _ _) := by
          funext j
          cases j <;> rfl
        rw [he]
        exact h.comp _ (Equiv.sumComm _ _).injective)).2
  exact h'.comp (fun j : S => j.val) Subtype.val_injective

/-- The field of any list over the ordinary table depends only on the
unordered labels that occur. No independence assumption is needed. -/
theorem relative_field (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B) (b : L → Square J) :
    generated (base B D) (value D ∘ b) =
      generated (base B D) (chosen D (Set.range (forget ∘ b))) := by
  let C := base B D
  have cf (F : IntermediateField C ℂ) (p : Square J) :
      value D (upper (forget p)) ∈ F ↔ value D p ∈ F := by
    have ha : algebraicClosure ℚ ℂ ≤ F.restrictScalars ℚ :=
      fun _ hx => F.algebraMap_mem (⟨_,C.algebraMap_mem (⟨_,hB hx⟩ : B)⟩ : C)
    have h (a) : D.ordinary a ∈ F.restrictScalars ℚ :=
      F.algebraMap_mem (⟨_,IntermediateField.subset_adjoin B _ ⟨a,rfl⟩⟩ : C)
    exact upper_iff D ha h p
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    exact (cf _ (b l)).mp (IntermediateField.subset_adjoin C _ ⟨⟨_,l,rfl⟩,rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨_,l,rfl⟩,rfl⟩
    exact (cf _ (b l)).mpr (IntermediateField.subset_adjoin C _ ⟨l,rfl⟩)

variable [Fintype I] [∀ i, Fintype (J i)]

/-- Exact increment over the ordinary field from arbitrary ordered readings. -/
theorem relative_rank (hB : algebraicClosure ℚ ℂ ≤ B)
    (hi : AlgebraicIndependent B D.numbers) (b : L → Square J) :
    Algebra.trdeg (base B D) (generated (base B D) (value D ∘ b)) =
      ((Set.range (forget ∘ b)).ncard : Cardinal) := by
  rw [relative_field D hB b, ← Nat.card_coe_set_eq, Nat.cast_card]
  exact (independent_iff_trdeg _ _).mp (chosen_independent hi _)

/-- The ordinary field can be formed directly after the geometric tests.
The conclusion measures only the third-kind part and includes diagonals. -/
theorem square_increment (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (data : ∀ N (d : Period.Slice I (Period.Affine J) N → B),
      Nonempty (Period.GeometricTest D.M (Period.pathValues D) N d)) :
    Algebra.trdeg (base B D) (generated (base B D) (value D)) =
      (↑(∑ i, Nat.choose (Fintype.card (J i) + 1) 2) : Cardinal) := by
  have h := relative_rank hB (Period.joint_legendre D hB hT data) (id : Square J → Square J)
  have hs : Function.Surjective (forget (J := J)) := fun p => ⟨upper p,forget_upper p⟩
  rw [Function.comp_id,Function.comp_id,Set.range_eq_univ.mpr hs,Set.ncard_univ] at h
  simpa only [Nat.card_eq_fintype_card,Pair,Fintype.card_sigma,Sym2.card] using h

end OddZeta.V3.Legendre.Third

#lint+ docBlameThm
