module

import Batteries.Tactic.Lint
public import OddZeta.V3.AbelianRankRows

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Degree over complete periods for arbitrary sublists · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.AbelianRank

open Submodule Beta
open scoped Classical

variable {K B E I J : Type} [Field K] [Field B] [Field E]
    [Algebra K B] [Algebra B E] [Fintype J] {M : I → J → K}

/-- A basis taken from the de Rham rows generates the same field
as the whole table, before the fixed-line test is used. -/
theorem field {L : Type} [Fintype L] (c : I → B) (z : J → E) (e : L → I)
    (hs : span K (Set.range (M ∘ e)) = span K (Set.range M)) :
    generated B (read c M z) = generated B (read c M z ∘ e) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    have hmem : M i ∈ span K (Set.range (M ∘ e)) := by
      rw [hs]
      exact subset_span ⟨i,rfl⟩
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K).mp hmem
    rw [combine c z e i a ha]
    let F := generated B (read c M z ∘ e)
    apply F.add_mem (F.algebraMap_mem _)
    apply F.sum_mem
    intro k _
    rw [Algebra.smul_def]
    exact F.mul_mem (F.algebraMap_mem _) (IntermediateField.subset_adjoin B _ ⟨k,rfl⟩)
  · rintro _ ⟨k,rfl⟩
    exact IntermediateField.subset_adjoin B _ ⟨e k,rfl⟩

variable [Fintype I] {z : J → E}

/-- The relative transcendence degree of an arbitrary subtable equals
the rank over the original smaller field, including rank zero. -/
theorem degree (hz : AlgebraicIndependent B z) (c : I → B) (M : I → J → K) :
    Algebra.trdeg B (generated B (read c M z)) =
      ↑(Module.finrank K (span K (Set.range M))) := by
  obtain ⟨L,e,he,hs,hi⟩ := exists_linearIndependent' K M
  let : Fintype L := Fintype.ofInjective e he
  rw [field c z e hs, ← hs, finrank_span_eq_card hi, ← Cardinal.mk_fintype]
  exact (independent_iff_trdeg B _).mp (independent hz (c ∘ e) hi)

/-- The original entries are independent exactly for independent
restrictions of differential classes. -/
theorem independent_iff (hz : AlgebraicIndependent B z) (c : I → B) :
    AlgebraicIndependent B (read c M z) ↔ LinearIndependent K M := by
  rw [independent_iff_trdeg, degree hz, Cardinal.mk_fintype, Nat.cast_inj,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

end OddZeta.V3.AbelianRank

#lint+ docBlameThm
