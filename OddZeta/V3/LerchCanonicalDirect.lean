module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete ordinary table from direct product tests alone · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


open MvPolynomial

/-- Direct tests for every finite retained ordinary table. The arithmetic rank
theorems are already unconditional for all such tables. -/
def DirectOrdinary : Prop := ∀ J : Finset Index, Ordinary.Table J → Direct J

/-- All retained entries are independent over the old field under just these
product tests, even without independence of the old coordinate list. -/
theorem retained_direct (tests : DirectOrdinary) :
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
  obtain ⟨h₁,h₂⟩ := ordinary_arithmetic hJ
  have hi := sufficient (tests J hJ) (fun i h ↦ hJ.no_cubic ⟨i,h⟩) h₁ h₂
  let f := fun i : t ↦ (⟨a i,mem_image_of_mem a (mem_univ i)⟩ : J)
  have hf : Function.Injective f := fun _ _ he ↦
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : J ↦ z.val) he)))
  exact hi.comp f hf

/-- Both ordinary identities, exact degrees and relation ideals under the
old and joint product tests. No mixed dilogarithm upper bound is used. -/
theorem ordinary_direct (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (tests : DirectOrdinary) : OrdinaryConclusion := by
  have h := retained_direct tests
  have hj := (joint_iff _).mpr ⟨Character.joint C tc,h⟩
  refine ⟨hj,ordinary_count h,ker_aeval_constants h omittedConstant (fun _ ↦ rfl),
    ker_aeval_known hj (fun i ↦ ?_)⟩
  rw [aeval_rename,omitted_eval]
  rfl

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
