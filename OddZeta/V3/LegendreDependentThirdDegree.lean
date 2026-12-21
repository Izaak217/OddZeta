module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

For any sublist the rational matrix bounds the relative degree
without a comparison conjecture. Joint independence of the basis readings
and the logarithmic complement gives the exact degree and the criterion.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

open Submodule

variable {I : Type} {J : I → Type} {D : Samples J} {B : IntermediateField ℚ ℂ} {U : Type}

/-- Undo the normalization in any overfield of the ordinary values. -/
theorem Ground.mem_iff (h : Ground D B) (K : IntermediateField B ℂ) (p : Square J) :
    value D p ∈ K ↔ T D p ∈ K := by
  have ha : scale D p.1 p.2.2 ∈ K :=
    K.algebraMap_mem (⟨_,h.scale_mem p.1 p.2.2⟩ : B)
  have hc : offset D p.1 p.2.2 * first D p.1 p.2.1 ∈ K :=
    K.algebraMap_mem (⟨_,B.mul_mem (h.offset_mem p.1 p.2.2) (h.first_mem p.1 p.2.1)⟩ : B)
  refine ⟨fun hp => K.sub_mem (K.mul_mem ha hp) hc,fun hp => ?_⟩
  have hv := K.div_mem (K.add_mem hp hc) ha
  rwa [T,sub_add_cancel,mul_div_cancel_left₀ _ (scale_ne _ _ _)] at hv

/-- The original sublist and its normalized version generate the same field. -/
theorem Ground.field (h : Ground D B) (b : U → Square J) :
    generated B (value D ∘ b) = generated B (T D ∘ b) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨u,rfl⟩
    exact (h.mem_iff _ (b u)).mpr (IntermediateField.subset_adjoin B _ ⟨u,rfl⟩)
  rintro _ ⟨u,rfl⟩
  exact (h.mem_iff _ (b u)).mp (IntermediateField.subset_adjoin B _ ⟨u,rfl⟩)

variable [Fintype I] [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] {s : D.Selection}
variable {W : Type} [Fintype W] {w : W → ℂ} {g : Differential s} [Fintype U]

/-- Upper bound from the two pole eliminations alone. -/
theorem Expansion.bound (e : Expansion g B w) (h : Ground D B) (b : U → Square J) :
    Algebra.trdeg B (generated B (value D ∘ b)) ≤
      ↑(Module.finrank ℚ (span ℚ (Set.range (e.matrix ∘ b)))) := by
  obtain ⟨L,t,ht,hs,hu⟩ := exists_linearIndependent' ℚ (e.matrix ∘ b)
  let : Fintype L := Fintype.ofInjective t ht
  rw [h.field b,e.read_eq h b,AbelianRank.field _ _ t hs,← hs,
    finrank_span_eq_card hu,← Cardinal.mk_fintype]
  exact generated_bound _ _

/-- Exact relative degree of any list of actual third-kind entries. -/
theorem Expansion.degree (e : Expansion g B w) (h : Ground D B)
    (hi : AlgebraicIndependent B (generators s w)) (b : U → Square J) :
    Algebra.trdeg B (generated B (value D ∘ b)) =
      ↑(Module.finrank ℚ (span ℚ (Set.range (e.matrix ∘ b)))) := by
  rw [h.field b,e.read_eq h b]
  exact AbelianRank.degree hi _ _

/-- Arbitrary selections can be checked for independence by rational row operations. -/
theorem Expansion.independent_iff (e : Expansion g B w) (h : Ground D B)
    (hi : AlgebraicIndependent B (generators s w)) (b : U → Square J) :
    AlgebraicIndependent B (value D ∘ b) ↔ LinearIndependent ℚ (e.matrix ∘ b) := by
  rw [independent_iff_trdeg,h.field b,e.read_eq h b,← independent_iff_trdeg]
  exact AbelianRank.independent_iff hi _

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
