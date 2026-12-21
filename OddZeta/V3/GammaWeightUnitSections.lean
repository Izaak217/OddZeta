module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary complete sections of reduced numerators · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

/-- Every full section of reduced classes spans the complete unit subspace.
The order of the rows and the choices of signs are immaterial. -/
theorem section_span (hn : 3 ≤ N) (x : ι → (ZMod N)ˣ)
    (hc : Fintype.card ι = N.totient / 2)
    (hi : Function.Injective x) (hs : ∀ i j, x i ≠ -x j) :
    span ℚ (Set.range (unitWeight ∘ x)) = span ℚ (Set.range (unitWeight (N := N))) := by
  have : Fact (2 < N) := ⟨hn⟩
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨y,hy,he⟩ := representatives hn hi hs
  have hb : Function.Bijective y := by
    rw [Fintype.bijective_iff_injective_and_card]
    have := half_card (ZMod.neg_one_ne_one (n := N))
    exact ⟨hy,by omega⟩
  refine le_antisymm (span_mono (Set.range_comp_subset_range _ _)) ?_
  rw [← half_span hn]
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨i,rfl⟩ := hb.2 a
  rcases he i with h|h
  · exact subset_span ⟨i,by simp only [Function.comp_apply,h]⟩
  · have ht : unitWeight (x i) ∈ span ℚ (Set.range (unitWeight ∘ x)) :=
      subset_span ⟨i,rfl⟩
    rw [h,unit_neg] at ht
    exact neg_mem_iff.mp ht

/-- A table of exactly half the units is independent iff it is a section
and the bounded arithmetic test succeeds. -/
theorem section_iff (hn : 3 ≤ N) (x : ι → (ZMod N)ˣ)
    (hc : Fintype.card ι = N.totient / 2) :
    LinearIndependent ℚ (unitWeight ∘ x) ↔
      Function.Injective x ∧ (∀ i j, x i ≠ -x j) ∧ FullTest N := by
  have : Fact (2 < N) := ⟨hn⟩
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  have eqv (hi : Function.Injective x) (hs : ∀ i j, x i ≠ -x j) :
      LinearIndependent ℚ (unitWeight ∘ x) ↔ FullTest N := by
    have he : Fintype.card ι = Fintype.card (Half N) := by
      have := half_card (ZMod.neg_one_ne_one (n := N))
      omega
    rw [← half_iff_test hn,linearIndependent_iff_card_eq_finrank_span,
      linearIndependent_iff_card_eq_finrank_span,Set.finrank,Set.finrank,
      section_span hn x hc hi hs,half_span hn,he]
  refine ⟨fun h ↦ ?_,fun ⟨hi,hs,h⟩ ↦ (eqv hi hs).mpr h⟩
  obtain ⟨hi,hs⟩ := necessary h
  exact ⟨hi,hs,(eqv hi hs).mp h⟩

/-- The same full-section test in terms of ordinary positive numerators. -/
theorem full_numerator_iff (hn : 3 ≤ N) (a : ι → Num N)
    (ha : ∀ i, (a i).val.Coprime N) (hc : Fintype.card ι = N.totient / 2) :
    LinearIndependent ℚ (weight ∘ a) ↔
      Function.Injective a ∧ (∀ i j, (a i).val + (a j).val ≠ N) ∧ FullTest N := by
  let x := fun i ↦ unit (a i) (ha i)
  have he : unitWeight ∘ x = weight ∘ a := funext fun i ↦ unit_weight _ _
  rw [← he,section_iff hn x hc]
  simp only [Function.Injective,x,unit_eq_iff,ne_eq,opposite_iff]
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
