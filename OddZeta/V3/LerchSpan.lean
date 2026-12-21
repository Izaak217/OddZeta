module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchIndependence
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Independence and rank in a finite span of independent numbers · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Submodule

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype J]
  {x : J → A} {y : I → A}

/-- Within the finite linear span of independent coordinates, linear independence
already suffices for algebraic independence. -/
theorem algebraicIndependent_of_span_le (hx : AlgebraicIndependent K x)
    (h : span K (Set.range y) ≤ span K (Set.range x)) (hy : LinearIndependent K y) :
    AlgebraicIndependent K y := by
  classical
  have hrepr (i : I) : ∃ r : J → K, ∑ j, r j • x j = y i :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (h (subset_span ⟨i, rfl⟩))
  let M : I → J → K := fun i => Classical.choose (hrepr i)
  have hM : (Fintype.linearCombination K x) ∘ M = y :=
    funext fun i => Classical.choose_spec (hrepr i)
  have hli : LinearIndependent K M :=
    LinearIndependent.of_comp (Fintype.linearCombination K x) (hM.symm ▸ hy)
  rw [← hM]
  exact algebraicIndependent_rows hx hli

/-- Equal spans and equal finite cardinalities transfer independence in both directions.
Repetitions remain in the index counts, even if some numerical values coincide. -/
theorem algebraicIndependent_iff_of_span_eq [Fintype I]
    (h : span K (Set.range y) = span K (Set.range x))
    (hcard : Fintype.card I = Fintype.card J) :
    AlgebraicIndependent K y ↔ AlgebraicIndependent K x := by
  constructor
  · intro hy
    apply algebraicIndependent_of_span_le hy h.ge
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card J = Module.finrank K (span K (Set.range x))
    rw [← h, finrank_span_eq_card hy.linearIndependent, hcard]
  · intro hx
    apply algebraicIndependent_of_span_le hx h.le
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card I = Module.finrank K (span K (Set.range y))
    rw [h, finrank_span_eq_card hx.linearIndependent, hcard]

/-- The column rank of the realized values agrees with the coefficient rank on independent
coordinates. This also handles dependent rows, where full-rank transfer alone would not apply. -/
theorem finrank_rows {M : I → J → K} (hx : AlgebraicIndependent K x) :
    Module.finrank K (span K (Set.range (fun i => ∑ j, M i j • x j))) =
      Module.finrank K (span K (Set.range M)) := by
  let L := Fintype.linearCombination K x
  have hinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hx.linearIndependent
  change Module.finrank K (span K (Set.range (L ∘ M))) = _
  rw [Set.range_comp, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective L hinj _).finrank_eq.symm

omit [Fintype J] in
/-- A comparison on each block gives a comparison on the joint span. -/
theorem span_blocks_le {B : Type*} {v : B → I → A} {w : B → J → A}
    (h : ∀ b, span K (Set.range (v b)) ≤ span K (Set.range (w b))) :
    span K (Set.range (Function.uncurry v)) ≤ span K (Set.range (Function.uncurry w)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b, i⟩, rfl⟩
  have hsub : span K (Set.range (w b)) ≤ span K (Set.range (Function.uncurry w)) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨(b, j), rfl⟩
  exact hsub (h b (subset_span ⟨i, rfl⟩))

omit [Fintype J] in
/-- Equalities of block spans assemble in the common ambient space. No direct-sum
assumption about the blocks is needed. -/
theorem span_blocks {B : Type*} {v : B → I → A} {w : B → J → A}
    (h : ∀ b, span K (Set.range (v b)) = span K (Set.range (w b))) :
    span K (Set.range (Function.uncurry v)) = span K (Set.range (Function.uncurry w)) :=
  le_antisymm (span_blocks_le fun b => (h b).le) (span_blocks_le fun b => (h b).ge)

/-- The transfer can be made jointly with any fixed finite benchmark family, including
when that family's span intersects a block. -/
theorem algebraicIndependent_joint_of_span_eq [Fintype I] {B : Type*} [Fintype B] (b : B → A)
    (h : span K (Set.range y) = span K (Set.range x))
    (hcard : Fintype.card I = Fintype.card J) :
    AlgebraicIndependent K (Sum.elim b y) ↔ AlgebraicIndependent K (Sum.elim b x) := by
  apply algebraicIndependent_iff_of_span_eq
  · rw [Set.Sum.elim_range, Set.Sum.elim_range, Submodule.span_union, Submodule.span_union, h]
  · simp only [Fintype.card_sum, hcard]

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
