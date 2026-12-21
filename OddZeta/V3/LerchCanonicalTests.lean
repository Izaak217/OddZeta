module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalHigher
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direct product-row sufficiency without any pure kernel bound · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


open Symbols

namespace Lower

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P} {J : Finset Index}

/-- The two actual product tests for a family on which no column selection is
necessary. These ask for no orbit surjectivity, no pure rank and no basis. -/
def Tests (R : ArithmeticRanks J D) : Prop :=
  let w := weight J
  let z := entries J
  let old := oldValues w z
  Products.FirstStage (firstValues w z) (row R) ∧
    ∀ (s : Finset (Option (Nat.Primes ⊕ Character.Index) ⊕ First w)) (n : ℕ),
      ∃ (other : Higher w → ℂ) (prior : Prior (observedRows D.v (high J) other))
        (act : Motion prior (higherValues w z)),
        (∀ r, OldVanishing D r (prior.B r)) ∧
        Products.Checked (Products.joint old s (higherValues w z))
          (Products.joint old s ∘ (Subtype.val : act.orbit → _)) n

/-- First adjoin the Kummer rows, then obtain the full higher orbit on the
actual values. No comparison with an upper-bound dilogarithm space occurs. -/
theorem independent (R : ArithmeticRanks J D) (U : Universal D.v)
    (tests : Tests R) (hc : ∀ i ∈ J, ¬i.Cubic)
    (h₁ : LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)))
    (h₂ : LinearIndependent AlgNumbers (matrixTwo J D.v (pair U))) :
    AlgebraicIndependent comparisonField (entries J) := by
  apply (independent_split (weight J) _).mpr
  refine ⟨tests.1.independent (row_rank R h₁),?_⟩
  apply Products.independent (oldValues (weight J) (entries J))
    (higher_coefficient (weight J) (entries J))
  intro s n
  obtain ⟨other, prior, act, old, ht⟩ := tests.2 s n
  refine ⟨act.orbit,Subtype.val,?_,ht⟩
  intro y
  refine ⟨⟨y,act.full ?_ y⟩,rfl⟩
  intro r
  exact free R U h₂ (high J) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun i ↦ i.val.property) (fun i ↦ hc _ i.val.property) (fun i ↦ i.property) other r _ (old r)

end Lower

variable {J : Finset Index}

/-- Direct product systems for the original family with all canonical
arithmetic data already instantiated. -/
def Direct (J : Finset Index) : Prop :=
  Lower.Tests (actualRanks (D := canonical) bracketTensor_universal J)

/-- Sufficient arithmetic conditions for independence over the old field.
The geometric upper bound and the old field's own independence are both absent. -/
theorem sufficient (tests : Direct J) (hc : ∀ i ∈ J, ¬i.Cubic)
    (h₁ : LinearIndependent AlgNumbers (first J))
    (h₂ : LinearIndependent AlgNumbers (second J)) :
    AlgebraicIndependent comparisonField (entries J) :=
  Lower.independent (actualRanks (D := canonical) bracketTensor_universal J)
    bracketTensor_universal tests hc h₁ h₂

/-- The upper comparison is confined to the necessity direction. -/
theorem joint_direct (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Comparisons)
    (tests : (∀ i ∈ J, ¬i.Cubic) → LinearIndependent AlgNumbers (first J) →
      LinearIndependent AlgNumbers (second J) → Direct J) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) ∧
        LinearIndependent AlgNumbers (second J) := by
  refine ⟨required G,?_⟩
  rintro ⟨hc,h₁,h₂⟩
  exact (joint_iff _).mpr ⟨Character.joint C tc,sufficient (tests hc h₁ h₂) hc h₁ h₂⟩


end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
