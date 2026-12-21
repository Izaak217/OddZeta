module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreTable
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreConclusion · v3.0.0

Full-square field equality and the precise finite comparison
criterion for the unscaled analytic list.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Elliptic
open scoped Classical
open Set

namespace Samples

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    {B : IntermediateField ℚ ℂ} (D : Samples J)

/-- The full array of periods, including both orders, the complementary
second value and the complete third value at each retained characteristic. -/
def expanded : Set ℂ :=
  ⋃ i, entries (D.m i) (D.t i) (fun _ _ => True) ∪ extra (D.m i) (D.t i)

/-- The list indexed by period labels has exactly the expected range. -/
theorem numbers_range : range D.numbers =
    ⋃ i, entries (D.m i) (D.t i) (· ≤ ·) := by
  ext z
  constructor
  · rintro ⟨i|i|i|⟨i,j,h|h|k⟩,rfl⟩
    · exact mem_iUnion.mpr ⟨i,Or.inl rfl⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr (Or.inl rfl)⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr (Or.inr (Or.inl rfl))⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)))⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))))⟩
    exact mem_iUnion.mpr ⟨i,Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨j,k.val,k.property,rfl⟩))))⟩
  intro hz
  obtain ⟨i,h⟩ := mem_iUnion.mp hz
  rcases h with rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,k,hjk,rfl⟩
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  · exact ⟨.inr (.inr (.inl i)),rfl⟩
  · exact ⟨.inr (.inr (.inr ⟨i,j,.inl ()⟩)),rfl⟩
  · exact ⟨.inr (.inr (.inr ⟨i,j,.inr (.inl ())⟩)),rfl⟩
  exact ⟨.inr (.inr (.inr ⟨i,j,.inr (.inr ⟨k,hjk⟩)⟩)),rfl⟩

/-- Combine elementary field containments without independence between
the different components. -/
theorem combine {S T : I → Set ℂ} (he : ∀ i,
    B ⊔ IntermediateField.adjoin ℚ (S i) ≤ B ⊔ IntermediateField.adjoin ℚ (T i)) :
    B ⊔ IntermediateField.adjoin ℚ (⋃ i, S i) ≤
      B ⊔ IntermediateField.adjoin ℚ (⋃ i, T i) := by
  refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.mpr (iUnion_subset fun i => ?_))
  have hmono := IntermediateField.adjoin.mono ℚ (T i) (⋃ i, T i) (subset_iUnion T i)
  exact IntermediateField.adjoin_le_iff.mp
    (le_trans le_sup_right ((he i).trans (sup_le_sup_left hmono B)))

/-- The exact simultaneous field equality for all curves. -/
theorem field_eq (hB : algebraicClosure ℚ ℂ ≤ B) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) :
    B ⊔ IntermediateField.adjoin ℚ (range D.numbers) =
      B ⊔ IntermediateField.adjoin ℚ D.expanded := by
  rw [numbers_range,expanded]
  have he (i : I) := full_square (D.hm i) (D.ht i) (D.algm i) (D.algt i) hB hT
  exact le_antisymm (combine (fun i => (he i).le)) (combine (fun i => (he i).ge))

/-- The common determinant already belongs to every allowed base. -/
theorem delta_mem (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) :
    (-1/4:ℂ)*(2*(Real.pi:ℂ)*Complex.I) ∈ B :=
  B.mul_mem (B.div_mem (B.neg_mem B.one_mem) (by exact_mod_cast B.natCast_mem 4)) hT

variable [Fintype I] [∀ i, Fintype (J i)]

/-- Finite table tests for the genuine comparison entries imply the
joint algebraic independence of the unscaled analytic list. -/
theorem from_boxes (hB : algebraicClosure ℚ ℂ ≤ B) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (hi : ∀ N : ℕ, LinearIndependent B (Period.table D.M D.x ∘ (Period.embed (N := N)))) :
    AlgebraicIndependent B D.numbers := by
  let : Infinite B := Infinite.of_injective (algebraMap ℚ B) (algebraMap ℚ B).injective
  let δ : B := ⟨_,delta_mem hT⟩
  apply D.independent hB
  exact Period.free_of_boxes D.M D.x (fun _ => δ) (fun i => D.det_M i) hi

end Samples


end OddZeta.V3.Legendre

#lint+ docBlameThm
