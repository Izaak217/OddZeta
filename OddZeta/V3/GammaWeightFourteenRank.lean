module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFourteen
public import OddZeta.V3.GammaWeightExact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact rank two versus rank three at level fourteen · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Fourteen


open Exact Character.Distribution Submodule

/-- The residue ring at this level is nontrivial. -/
local instance : Nontrivial (ZMod 14) := ZMod.nontrivial_iff.mpr (by decide)

/-- An independent pair inside the list of coprime numerators. -/
def pair : Fin 2 → Num 14 := ![three,five]

/-- Two embeddings prove independence without a determinant algorithm. -/
theorem pair_independent : LinearIndependent ℚ (weight ∘ pair) := by
  let u := ZMod.unitOfCoprime 3 (show Nat.Coprime 3 14 by decide)
  have h1 : weight five 1 = 4 := by decide
  have h2 : weight three 1 = 8 := by decide
  have h3 : weight five u = 12 := by decide
  have h4 : weight three u = -4 := by decide
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have he : weight five 1 = 0 := congrFun h 1
    linarith
  · intro q h
    have ha : q * weight five 1 = weight three 1 := congrFun h 1
    have hb : q * weight five u = weight three u := congrFun h u
    rw [h1,h2] at ha
    rw [h3,h4] at hb
    linarith

/-- Every positive primitive sign representative is one of the three
listed numerators. -/
theorem exhaustive (a : Half 14) : ∃ i, numerator (rep a) = labels i := by
  have hv : (rep a).val.val < (-rep a).val.val := a.property
  have hu := (rep a).isUnit
  have hc := (ZMod.isUnit_iff_coprime (rep a).val.val 14).mp
    (by rw [ZMod.natCast_zmod_val];exact hu)
  have : NeZero (rep a).val := ⟨hu.ne_zero⟩
  rw [Units.val_neg,ZMod.val_neg_of_ne_zero] at hv
  have ht : ∀ n : Fin 7, n.val.Coprime 14 →
      n.val = 1 ∨ n.val = 3 ∨ n.val = 5 := by decide
  rcases ht ⟨(rep a).val.val,by omega⟩ hc with h|h|h
  · exact ⟨0,Subtype.ext h⟩
  · exact ⟨1,Subtype.ext h⟩
  · exact ⟨2,Subtype.ext h⟩

/-- The primitive three-row list has rank exactly two. -/
theorem labels_rank :
    Module.finrank ℚ (span ℚ (Set.range (weight ∘ labels))) = 2 := by
  let S := span ℚ (Set.range (weight ∘ pair))
  have he : span ℚ (Set.range (weight ∘ labels)) = S := by
    have h3 : weight three ∈ S := subset_span ⟨0,rfl⟩
    have h5 : weight five ∈ S := subset_span ⟨1,rfl⟩
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · change weight one ∈ S
        rw [dependence]
        exact S.add_mem h3 h5
      · exact h3
      · exact h5
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact subset_span ⟨1,rfl⟩
      · exact subset_span ⟨2,rfl⟩
  rw [he]
  unfold S
  rw [finrank_span_eq_card pair_independent,Fintype.card_fin]

/-- The exact-denominator rank is two, while allowing all divisors
brings back the missing odd line. -/
theorem ranks :
    Module.finrank ℚ (span ℚ (Set.range (unitWeight (N := 14)))) = 2 ∧
    Module.finrank ℚ (span ℚ (Set.range (weight (N := 14)))) = 3 := by
  have he : span ℚ (Set.range (unitWeight (N := 14))) =
      span ℚ (Set.range (weight ∘ labels)) := by
    apply le_antisymm
    · rw [← half_span (by decide : 3 ≤ 14)]
      apply span_le.mpr
      rintro _ ⟨a,rfl⟩
      obtain ⟨i,hi⟩ := exhaustive a
      exact subset_span ⟨i,by rw [Function.comp_apply,← hi,← unit_eq]; rfl⟩
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨unit (labels i) (admissible.1 i),unit_weight _ _⟩
  rw [he,labels_rank,rank (by decide : 3 ≤ 14)]
  decide

/-- Upper bound on the actual three Gamma values over every field
containing pi, before any period lower bound. -/
theorem degree (K : IntermediateField ℚ ℂ) (hπ : (Real.pi : ℂ) ∈ K) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (gamma ∘ labels))) ≤ 2 := by
  have h := trdeg_le K hπ labels
  rw [labels_rank] at h
  norm_num at h
  exact h

end Fourteen


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
