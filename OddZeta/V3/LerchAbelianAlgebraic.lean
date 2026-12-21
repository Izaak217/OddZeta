module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The algebraic divisor kernel equals the span of global units · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open scoped Alternating

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {v : ℂ → V}
  {K : IntermediateField ℚ AlgNumbers}

/-- Recover a linear combination over algebraic scalars from its rational
components, in any algebraic-linear target subspace. -/
theorem assemble {c : I → AlgNumbers} {y : I → V} {S : Submodule AlgNumbers V}
    (h : ∀ f : AlgNumbers →ₗ[ℚ] ℚ, (∑ i, f (c i) • y i) ∈ S) :
    (∑ i, c i • y i) ∈ S := by
  let b := Module.Free.chooseBasis ℚ AlgNumbers
  let s := univ.biUnion fun i ↦ (b.repr (c i)).support
  have he (i : I) : (∑ j ∈ s, b.coord j (c i) • b j) = c i := by
    have hs : (b.repr (c i)).support ⊆ s :=
      subset_biUnion_of_mem (fun k ↦ (b.repr (c k)).support) (mem_univ i)
    have hu := b.linearCombination_repr (c i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs _ (by simp)] at hu
    exact hu
  have ht : (∑ i, c i • y i) = ∑ j ∈ s, b j • ∑ i, b.coord j (c i) • y i := by
    simp only [Finset.smul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ ↦ ?_)
    conv_lhs => rw [← he i, sum_smul]
    exact sum_congr rfl fun j _ ↦ (smul_assoc _ _ _).trans (smul_comm _ _ _)
  rw [ht]
  exact S.sum_mem fun j _ ↦ S.smul_mem _ (h (b.coord j))

/-- Rational extraction applies to all the places simultaneously. -/
theorem combination_unit (h : IsBracket v) (U : Universal v)
    (x : I → Additive Kˣ) (c : I → AlgNumbers)
    (hd : ∀ r, valuation U r (∑ i, c i • raw v (x i)) = 0) :
    (∑ i, c i • raw v (x i)) ∈ unitSpace v K := by
  apply assemble
  intro f
  refine rational_unit h U (Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (x i))))) ?_
  intro r
  let L := (valuation U r).restrictScalars AlgNumbers
  have he : (∑ i, c i • (r.ord (number (x i)) : ℂ)) = 0 := by
    have ht : L (∑ i, c i • raw v (x i)) = 0 := hd r
    simp only [map_sum,map_smul,L,LinearMap.restrictScalars_apply,raw,
      valuation_apply U r (number_ne _)] at ht
    exact ht
  have he' := Alternating.extract he f
  change (L.restrictScalars ℚ) (∑ i, f (c i) • raw v (x i)) = 0
  rw [map_sum]
  simp_rw [map_smul]
  simp only [L,LinearMap.restrictScalars_apply,raw,valuation_apply U r (number_ne _),
    Rat.smul_def,← Rat.cast_mul,← Rat.cast_sum,he',Rat.cast_zero]

/-- At each fixed level the algebraic kernel of all normalized valuations
is spanned by the brackets of the actual global units of that field. -/
theorem kernel_unit (h : IsBracket v) (U : Universal v) {z : V} (hz : z ∈ levelSpace v K)
    (hd : ∀ r, valuation U r z = 0) : z ∈ unitSpace v K := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  rw [Finsupp.sum,← Finset.sum_attach] at hc
  rw [← hc] at hd ⊢
  exact combination_unit h U (fun i : c.support ↦ i.val) (fun i ↦ c i.val) hd

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
