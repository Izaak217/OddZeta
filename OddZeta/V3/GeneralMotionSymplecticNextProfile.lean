module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticNext
public import OddZeta.V3.GeneralMotionSymplecticBatch

/-! # Propagation of cleared rows together with arithmetic flags · v3.0.0

After reducing a finite list to one bounded coefficient comparison,
keep the actual joined arithmetic representation of that same row
for the following genus.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)
open GeneralMotion (Regular PolynomialMap)
open scoped Classical

variable {Γ K B : Type} [Group Γ] [Field K] {H : Subgroup Γ}
    {r : Γ → B → K} {h g : ℕ}

open Period (OldRow Powers)

variable {U I J F L : Type} [Fintype U] [Fintype I] [LinearOrder J] [Fintype J]
    [Field F] [Algebra F ℂ] [Fintype B] [Field L] [Algebra L ℂ]
    [Algebra ℚ_[2] K] [CharZero K] {T : RowTheory Γ K}
    {x : U → ℂ} {y : Affine I J → ℂ} {N : ℕ}
    {c : B → Powers U N × Powers (Affine I J) N → F}

attribute [local instance] Batch.finD Batch.addV Batch.modV Batch.finC

namespace Batch

/-- Reuse the raw profile of the old row and a dimensionally marked
place at the indicated subgroup. -/
def Ready (P : Batch T x y N c) (h : ℕ) (H : Subgroup Γ) : Prop :=
  Nonempty (Profile h H P.old.r) ∧
    ∃ X : Place H P.E P.old.r P.u P.v, X.Size h

omit [Fintype B] in
/-- Clearing the comparison preserves a profile for each higher genus. -/
theorem Ready.cleared [CharZero F] {P : Batch T x y N c} (hP : P.Ready h H)
    (lt : h < g) (target : B → L)
    (hc : Cleared x y (fun b => algebraMap L ℂ (target b)) c) :
    ∃ row : OldRow T target, Nonempty (Profile g H row.r) := by
  obtain ⟨δ,hn,he⟩ := hc
  obtain ⟨⟨old⟩,X,size⟩ := hP
  exact ⟨P.row target δ hn (fun b => he b inferInstance),⟨X.next old size lt N⟩⟩

end Batch

/-- Each finite family in the enlarged field admits a single
coefficient row whose raw arithmetic profile is ready for any
specified strictly larger genus. -/
theorem next_profile [CharZero F] (lt : h < g) (target : B → L)
    (mem : ∀ b, algebraMap L ℂ (target b) ∈
      IntermediateField.adjoin F (Set.range (Sum.elim x y)))
    (data : ∀ n (a : B → Powers U n × Powers (Affine I J) n → F),
      ∃ P : Batch T x y n a, P.Ready h H) :
    ∃ row : OldRow T target, Nonempty (Profile g H row.r) := by
  obtain ⟨n,a,ha⟩ := exists_cleared (F := F) x y (fun b => algebraMap L ℂ (target b)) mem
  obtain ⟨P,hP⟩ := data n a
  exact hP.cleared lt target ha
end OddZeta.V3.Symplectic

#lint+ docBlameThm
