module

import Batteries.Tactic.Lint
public import OddZeta.V3.AbelianRankDegree
public import OddZeta.V3.AbelianRankCosets



/-! # Dimension of the path span modulo complete periods · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.AbelianRank

open Submodule
open scoped Classical

variable {K B E I J : Type} [Field K] [Field B] [Field E]
    [Algebra K B] [Algebra B E] [Fintype J] {z : J → E}

/-- An independent subfamily remains independent modulo constants. -/
theorem linear_mod [Fintype I] {M : I → J → K} (hz : AlgebraicIndependent B z)
    (hi : LinearIndependent K M) (c : I → B) :
    LinearIndependent B (reduce B E ∘ read c M z) := by
  exact independent_modulo (independent hz c hi)

/-- Relations of the restriction matrix give linear relations
modulo periods. This implication uses the affine formula only. -/
theorem linear_span {L : Type} [Fintype L] {M : I → J → K} (c : I → B) (z : J → E)
    (e : L → I) (hs : span K (Set.range (M ∘ e)) = span K (Set.range M)) :
    span B (Set.range (reduce B E ∘ read c M z)) =
    span B (Set.range (reduce B E ∘ read (c ∘ e) (M ∘ e) z)) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    have hmem : M i ∈ span K (Set.range (M ∘ e)) := by
      rw [hs]
      exact subset_span ⟨i,rfl⟩
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K).mp hmem
    rw [Function.comp_apply,combine c z e i a ha,map_add,reduce_scalar,zero_add,map_sum]
    apply sum_mem
    intro k _
    rw [map_smul]
    exact smul_mem _ _ (subset_span ⟨k,rfl⟩)
  · rintro _ ⟨k,rfl⟩
    exact subset_span ⟨e k,rfl⟩

/-- The dimension of the cosets over the enlarged base is the original
rank over K, including the cases of coincident or torsion points. -/
theorem dimension [Fintype I] (hz : AlgebraicIndependent B z) (c : I → B)
    (M : I → J → K) :
    Module.finrank B (span B (Set.range (reduce B E ∘ read c M z))) =
    Module.finrank K (span K (Set.range M)) := by
  obtain ⟨L,e,he,hs,hi⟩ := exists_linearIndependent' K M
  let : Fintype L := Fintype.ofInjective e he
  rw [linear_span c z e hs, ← hs, finrank_span_eq_card hi,
    finrank_span_eq_card (linear_mod hz hi (c ∘ e))]
end OddZeta.V3.AbelianRank

#lint+ docBlameThm
