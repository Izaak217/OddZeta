module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalMixed
public import OddZeta.V3.LerchCanonicalSample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite algebraic valuation and exterior tests for the primitive family · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating

variable {J : Finset Index}

/-- First-order readings at actual finite places. -/
def valuations (J : Finset Index) : Readings (first J) Place where
  read := LinearMap.id
  injective := Function.injective_id
  algebraic := matrixOne_algebraic canonical

/-- Second-order readings in an arbitrary rational bracket basis. Their
algebraicity uses no existence or rank hypothesis about mixed periods. -/
def wedges {V P T : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    (U : Universal D.v) (b : Module.Basis T ℚ V) (J : Finset Index) :
    Readings (matrixTwo J D.v (pair U)) (T × T) where
  read := (coordinates b).restrictScalars AlgNumbers
  injective := coordinates_injective b
  algebraic := by
    intro i t
    have he : matrixTwo J D.v (pair U) i =
        i.val.evaluate 2 (fun x ↦ pair U (D.left x) (D.v x)) := by
      rw [Index.evaluate_eq]
      simp only [Places.left,map_neg,LinearMap.neg_apply]
      exact (endpointSymbol_two D.bracket (pair U) (fun x ↦ by rw [pair_apply,sub_self])
        i.val.hp.one_lt i.val.h i.val.χ).symm
    rw [he,Index.evaluate,map_sum,Finset.sum_apply]
    apply sum_mem
    intro s _
    rw [map_smul,Pi.smul_apply,LinearMap.restrictScalars_apply]
    obtain ⟨a,ha⟩ := rational U b t (i.val.argument_mem s)
    rw [ha]
    exact mul_mem (i.val.weight 2 s).property (by simp)

/-- A rational basis is only used to read the alternating tensors. The
rank and the relation space are independent of the basis. -/
def chosen {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    (U : Universal D.v) (J : Finset Index) :=
  wedges U (Module.Free.chooseBasis ℚ V) J

/-- Exterior readings on the actual universal bracket space. -/
def exteriorReadings (J : Finset Index) := chosen (D := canonical) bracketTensor_universal J

/-- The exact finite matrices cut out the same two kernels on the actual
labeled columns, before applying any geometric comparison. -/
theorem finite_kernels (J : Finset Index) :
    (∀ c : lowPart J 1 → AlgNumbers, (∑ i, c i • first J i) = 0 ↔
      (∑ i, c i • (valuations J).matrix i) = 0) ∧
    (∀ c : lowPart J 2 → AlgNumbers, (∑ i, c i • second J i) = 0 ↔
      (∑ i, c i • (exteriorReadings J).matrix i) = 0) :=
  ⟨(valuations J).relations,(exteriorReadings J).relations⟩

/-- Both finite matrices recover the two original ranks, also for rank zero. -/
theorem finite_ranks (J : Finset Index) :
    columnRank (first J) = columnRank (valuations J).matrix ∧
    columnRank (second J) = columnRank (exteriorReadings J).matrix :=
  ⟨(valuations J).rank,(exteriorReadings J).rank⟩

variable {A : Selection (first J)} {B : Selection (second J)}

/-- The joint numerical criterion with genuinely finite tests over the
algebraic numbers. The selection of independent rows is noncomputable. -/
theorem finite_joint (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Comparisons) (rows : Rows G A B) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (valuations J).matrix ∧
        LinearIndependent AlgNumbers (exteriorReadings J).matrix :=
  (joint C tc G rows).trans (and_congr_right fun _ ↦ and_congr
    (valuations J).independent (exteriorReadings J).independent)

/-- The exact relative degree counts only the regular labels and the
ranks of two finite matrices over the algebraic numbers. -/
theorem finite_degree (G : Comparisons) (rows : Rows G A B) :
    Algebra.trdeg comparisonField (IntermediateField.adjoin comparisonField
      (Set.range (entries J))) =
      (newCount J (valuations J).matrix (exteriorReadings J).matrix : Cardinal) := by
  rw [relative G rows,newCount,newCount,(finite_ranks J).1,(finite_ranks J).2]

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
