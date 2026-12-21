module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeOld
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

The old subspace maps into the actual field formed from the benchmark
and all damped values of order one. No individual phase logarithm is
inserted into that field by its definition.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

/-- The Fourier identity in weight one, up to the algebraic Tate line. -/
theorem damped_difference (i : Damped) :
    reading (dampedClass i) - i.val.value ∈ Submodule.span AlgNumbers {tau} := by
  have hn : ¬i.val.Special := fun h => by have := h.2.1; have := i.property; omega
  have he : i.val.value = ∑ a : i.val.Phases, i.val.scalar a • li (i.val.radical a) 1 := by
    rw [← i.val.sample_li,Index.sample,ite_eq_right hn,i.property]
    rfl
  rw [he,dampedClass,map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro a _
  rw [map_smul,← smul_sub,map_neg]
  apply Submodule.smul_mem
  obtain ⟨ha,_,h⟩ := i.val.radical_data a
  have hz : 1 - i.val.radical a ≠ 0 := sub_ne_zero.mpr fun e => h.ne (by rw [← e,norm_one])
  rw [li_one h,read_bracket (sub_mem (one_mem _) ha) hz,neg_sub,sub_neg_eq_add,sub_add_cancel]
  have hu : (Abelian.turns (1 - i.val.radical a):AlgNumbers) • tau ∈
      Submodule.span AlgNumbers {tau} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  simpa only [Algebra.smul_def,map_ratCast] using hu

/-- The actual old family at the logarithmic step. -/
abbrev BaseIndex := Option (Nat.Primes ⊕ Character.Index) ⊕ Damped

/-- Existing benchmark values together with whole first-order damped values. -/
def baseValues : BaseIndex → ℂ := Sum.elim Character.values (fun i => i.val.value)

/-- Coefficient field at the logarithmic step. -/
abbrev baseField : IntermediateField ℚ ℂ :=
  (IntermediateField.adjoin AlgNumbers (Set.range baseValues)).restrictScalars ℚ

/-- The benchmark is a subfield of the first-order field. -/
theorem comparison_le : comparisonField ≤ baseField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x (hx|⟨i,rfl⟩)
  · exact (IntermediateField.adjoin AlgNumbers (Set.range baseValues)).algebraMap_mem
      (⟨x,hx⟩ : AlgNumbers)
  exact IntermediateField.subset_adjoin AlgNumbers (Set.range baseValues) ⟨.inl i,rfl⟩

/-- The Tate ambiguity is already in the benchmark. -/
theorem tate_mem {z : ℂ} (hz : z ∈ Submodule.span AlgNumbers {tau}) : z ∈ comparisonField := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact smul_mem_comparison a tau_mem_comparison

/-- Every old class has an evaluation in the actual old logarithmic field. -/
theorem old_mem (j : Earlier) : reading (oldClass j) ∈ baseField := by
  rcases j with p|i|i
  · change reading (bracket (p.val:ℂ)) ∈ _
    rw [read_prime]
    exact comparison_le (values_mem_comparison (some (.inl p)))
  · change reading (unitClass i) ∈ _
    rw [read_unit]
    exact comparison_le (values_mem_comparison (some (.inr i.val)))
  have hi : i.val.value ∈ baseField :=
    IntermediateField.subset_adjoin AlgNumbers (Set.range baseValues) ⟨.inr i,rfl⟩
  change reading (dampedClass i) ∈ baseField
  simpa only [sub_add_cancel] using baseField.add_mem
    (comparison_le (tate_mem (damped_difference i))) hi

/-- The full old evaluation space lies in the old logarithmic field. -/
theorem known_mem (x : ℂ) (hx : x ∈ known) : x ∈ baseField := by
  obtain ⟨_,⟨v,hv,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  apply baseField.add_mem _ (comparison_le (tate_mem hz))
  clear hx
  induction hv using Submodule.span_induction with
  | mem y hy => obtain ⟨j,rfl⟩ := hy; exact old_mem j
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb =>
    rw [map_smul]
    exact mul_mem (comparison_le (algebraics_le_comparison a.property)) hb

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
