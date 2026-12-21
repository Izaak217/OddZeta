module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalMixed
public import OddZeta.V3.LerchAbelianQuadratic
public import OddZeta.V3.LerchOrdinaryMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete ordinary theorem from the common geometric comparisons · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


open MvPolynomial

/-- Every finite retained ordinary table may use its own two bases and
product presentations. No prime sign or arithmetic rank is a parameter. -/
def OrdinaryRows (G : Comparisons) : Prop :=
  ∀ J : Finset Index, Ordinary.Table J →
    ∃ (A : Selection (first J)) (B : Selection (second J)), Rows G A B

/-- Both normalized low matrices have full column rank on all the retained
ordinary labels, even if the two endpoint shifts occur at the same prime. -/
theorem ordinary_ranks (G : Comparisons) {J : Finset Index} (hJ : Ordinary.Table J) :
    LinearIndependent AlgNumbers (first J) ∧ LinearIndependent AlgNumbers (second J) :=
  ⟨hJ.rank_one quadratic,
    hJ.rank_two quadratic (exterior bracketTensor_universal G.presentations)⟩

/-- The retained values are independent over the benchmark, with no
explicit arithmetic action left in the hypotheses. -/
theorem retained (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Comparisons) (rows : OrdinaryRows G) :
    AlgebraicIndependent comparisonField keptValue := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  let a := fun i : t ↦ i.val.val.val
  let J := univ.image a
  have hJ : Ordinary.Table J := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j.val.val.property,j.val.property⟩
  obtain ⟨A,B,h⟩ := rows J hJ
  have hi := hJ.entries_independent
    (E := exterior bracketTensor_universal G.presentations) quadratic A B (complete C tc G h)
  let f := fun i : t ↦ (⟨a i,mem_image_of_mem a (mem_univ i)⟩ : J)
  have hf : Function.Injective f := fun _ _ he ↦
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : J ↦ z.val) he)))
  exact hi.comp f hf

/-- The whole ordinary table, its exact finite degrees and the two
polynomial relation ideals follow from the same joint inputs. -/
theorem ordinary (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Comparisons) (rows : OrdinaryRows G) : OrdinaryConclusion := by
  have h := retained C tc G rows
  have hj := (joint_iff _).mpr ⟨Character.joint C tc,h⟩
  refine ⟨hj,ordinary_count h,ker_aeval_constants h omittedConstant (fun _ ↦ rfl),
    ker_aeval_known hj (fun i ↦ ?_)⟩
  rw [aeval_rename,omitted_eval]
  rfl

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
