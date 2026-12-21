module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalDirect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Necessary first tests and exact localization of the comparison input · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


variable {J : Finset Index}

/-- An independent test has zero kernel regardless of the numerical list. -/
theorem kernel_of_independent {I V : Type} [Fintype I] [AddCommGroup V] [Module AlgNumbers V]
    {M : I → V} (h : LinearIndependent AlgNumbers M) (z : I → ℂ) : KernelLands M z := by
  intro a ha
  rw [Fintype.linearCombination_apply] at ha
  have h0 : a = 0 := funext (Fintype.linearIndependent_iff.mp h a ha)
  rw [h0,map_zero]
  exact zero_mem _

/-- The cubic and first-matrix obstructions hold unconditionally. For this
projection of the assertion one can leave all weight-two labels formal. -/
theorem required_first
    (h : AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values)) :
    (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) := by
  let b := Pi.basisFun AlgNumbers (lowPart J 2)
  obtain ⟨A⟩ := selection_exists (first J)
  obtain ⟨B⟩ := selection_exists b
  have h' := joint_necessary A B (kernel_one J) (kernel_of_independent b.linearIndependent _) h
  exact ⟨h'.1,h'.2.1⟩

/-- If the exterior test already has full column rank, obstruction and
sufficiency use no upper-bound geometric comparison at any input. -/
theorem joint_full_second (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (h₂ : LinearIndependent AlgNumbers (second J))
    (tests : (∀ i ∈ J, ¬i.Cubic) → LinearIndependent AlgNumbers (first J) → Direct J) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) := by
  refine ⟨required_first,?_⟩
  rintro ⟨hc,h₁⟩
  exact (joint_iff _).mpr ⟨Character.joint C tc,sufficient (tests hc h₁) hc h₁ h₂⟩

/-- The mixed extension bound is needed only in the precise remaining
case after the first two elementary obstructions and the positive rank test. -/
theorem localized (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (upper : (∀ i ∈ J, ¬i.Cubic) → LinearIndependent AlgNumbers (first J) →
      ¬LinearIndependent AlgNumbers (second J) → Comparisons)
    (lower : (∀ i ∈ J, ¬i.Cubic) → LinearIndependent AlgNumbers (first J) →
      LinearIndependent AlgNumbers (second J) → Direct J) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) ∧
        LinearIndependent AlgNumbers (second J) := by
  constructor
  · intro h
    obtain ⟨hc,h₁⟩ := required_first h
    refine ⟨hc,h₁,?_⟩
    by_contra h₂
    exact h₂ (required (upper hc h₁ h₂) h).2.2
  · rintro ⟨hc,h₁,h₂⟩
    exact (joint_iff _).mpr ⟨Character.joint C tc,sufficient (lower hc h₁ h₂) hc h₁ h₂⟩


end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
