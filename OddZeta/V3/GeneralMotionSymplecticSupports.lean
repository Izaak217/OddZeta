module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSource
public import OddZeta.V3.GeneralMotionSymplecticSuccessor

/-! # Compatible finite fields of definition · v3.0.0

The full coefficient row is chosen before the subgroup. Its
profile exists at one finite restriction and passes to a common
refinement of each later test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp Perfect)
open GeneralMotion (Arithmetic Marking)
open Period (OldRow Powers Cyclic PairClosed moments)
open scoped Classical

variable {Γ K A B : Type} [Group Γ] [Field K] {g h : ℕ}
    {T : RowTheory Γ K} {H H' : Subgroup Γ} {r : Γ → B → K}

/-- A profile on one finite extension of the coefficient field of definition. -/
def Covered (g : ℕ) (r : Γ → B → K) : Prop :=
  ∃ H : Subgroup Γ, H.index ≠ 0 ∧ Nonempty (Profile g H r)

/-- A common denominator and a common arithmetic profile for any
finite list of coefficients. -/
def Supports (T : RowTheory Γ K) (F : Type) [Field F] [Algebra F ℂ] (g : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] (c : A → F), ∃ old : OldRow T c, Covered g old.r

/-- The arithmetic profile and any prescribed finite test meet on
a subgroup of finite index in the original group. -/
theorem Covered.common (X : Covered g r) (H : Subgroup Γ) (hH : H.index ≠ 0) :
    ∃ L : Subgroup Γ, L ≤ H ∧ L.index ≠ 0 ∧ Nonempty (Profile g L r) := by
  obtain ⟨H₀,hn,⟨D⟩⟩ := X
  exact ⟨H ⊓ H₀,inf_le_left,Subgroup.index_inf_ne_zero hH hn,⟨D.restrict inf_le_right⟩⟩

/-- Cyclicity for the common subgroup proves cyclicity on the test
subgroup itself. No equality of the two images is needed. -/
theorem cyclic_up (le : H' ≤ H) (h : Cyclic H' r) : Cyclic H r := by
  unfold Cyclic at h ⊢
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨k,rfl⟩
  exact ⟨Subgroup.inclusion le k,rfl⟩
end OddZeta.V3.Symplectic

#lint+ docBlameThm
