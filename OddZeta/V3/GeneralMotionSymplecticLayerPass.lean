module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticLayer
public import OddZeta.V3.GeneralMotionSymplecticRectangle

/-! # Passing a supported comparison to higher genera · v3.0.0

Clear every finite list with one rectangle. The compact and path
comparisons are then used only once. The old arithmetic realization
is retained in the larger profile.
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

variable {U I J F : Type} [Fintype U] [Fintype I] [LinearOrder J] [Fintype J]
    [Field F] [Algebra F ℂ] [Algebra ℚ_[2] K] [CharZero K]
    {x : U → ℂ} {y : Affine I J → ℂ} {n : ℕ}

variable [IsAlgClosed K] [CharZero F]

namespace Layer

variable (X : Layer T F g x y n)

include X in
/-- One common cleared coefficient list yields a supported row for
the next genus. This step makes no use of fixed lines. -/
theorem pass [Fintype A] {L : Type} [Field L] [Algebra L ℂ] (old : Supports T F g)
    (lt : g < h) (target : A → L) {c : A → Powers U n × Powers (Affine I J) n → F}
    (hc : Cleared x y (fun b => algebraMap L ℂ (target b)) c) :
    ∃ row : OldRow T target, Covered h row.r := by
  obtain ⟨row,hrow⟩ := old _ (X.cell.batch X.E c)
  obtain ⟨δ,hn,he⟩ := hc
  exact ⟨X.cell.successor X.E X.pair c row X.pure X.relative (X.cyclic hrow row.cyclic)
    target δ hn (fun b => he b inferInstance),X.covered hrow lt⟩

end Layer

/-- The field enlarged by this layer is itself supported at any
strictly larger genus. -/
theorem Supports.next (old : Supports T F g) (lt : g < h)
    (each : ∀ n, Nonempty (Layer T F g x y n)) :
    Supports T (IntermediateField.adjoin F (Set.range (Sum.elim x y))) h := by
  intro A _ target
  let L := IntermediateField.adjoin F (Set.range (Sum.elim x y))
  have mem (b : A) : algebraMap L ℂ (target b) ∈ L := (target b).property
  obtain ⟨n,c,hc⟩ := exists_cleared (F := F) x y _ mem
  obtain ⟨X⟩ := each n
  exact X.pass old lt target hc
end OddZeta.V3.Symplectic

#lint+ docBlameThm
