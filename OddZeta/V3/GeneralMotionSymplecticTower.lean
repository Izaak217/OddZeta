module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticLayerDetect
public import OddZeta.V3.GeneralMotionSymplecticLayerPass
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Increasing towers of distinct compact genera · v3.0.0

The groups and row theory are fixed across the finite tower.
Each layer knows the field of the earlier values, never any of
their arithmetic images. The latter are recovered by induction.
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

variable [Algebra ℚ_[2] K] [CharZero K]

/-- An ordered family of new factors, in strictly increasing genus.
The head is on the right of the sum so that its field is adjoined
before the tail. Empty initial and terminal tables are permitted. -/
inductive Tower (T : RowTheory Γ K) : ∀ (F : Type) [Field F] [Algebra F ℂ],
    ℕ → {A : Type} → (A → ℂ) → Prop
  /-- No further factors. -/
  | empty {F : Type} [Field F] [Algebra F ℂ] {g : ℕ} :
      Tower T F g (fun _ : Empty => 0)
  /-- A last factor with no extra empty summand in the output. -/
  | last {F : Type} [Field F] [Algebra F ℂ] [CharZero F] {g : ℕ}
      {U I J : Type} [Fintype U] [Fintype I] [LinearOrder J] [Fintype J]
      {x : U → ℂ} {y : Affine I J → ℂ} (each : ∀ n, Nonempty (Layer T F g x y n)) :
      Tower T F g (Sum.elim x y)
  /-- One individual comparison for each bound, followed by the
  remaining factors over the field of these new entries. -/
  | step {F : Type} [Field F] [Algebra F ℂ] [CharZero F] {g h : ℕ}
      {U I J A : Type} [Fintype U] [Fintype I] [LinearOrder J] [Fintype J]
      {x : U → ℂ} {y : Affine I J → ℂ} {z : A → ℂ}
      (each : ∀ n, Nonempty (Layer T F g x y n)) (lt : g < h)
      (tail : Tower T (IntermediateField.adjoin F (Set.range (Sum.elim x y))) h z) :
      Tower T F g (Sum.elim z (Sum.elim x y))

variable {F : Type} [Field F] [Algebra F ℂ] {z : A → ℂ}

omit [CharZero K] in
/-- Any such finite tower has a finite index set. -/
theorem Tower.finite (D : Tower T F g z) : Finite A := by
  induction D with
  | empty => infer_instance
  | last _ => infer_instance
  | step _ _ _ ih =>
    let _ := ih
    infer_instance

/-- Independent over the original coefficient field. Joint separation
and the new coefficient profile have both been proved layer by layer. -/
theorem Tower.independent [IsAlgClosed K] (D : Tower T F g z)
    (old : Supports T F g) (fixed : T.FixedLine) : AlgebraicIndependent F z := by
  induction D with
  | empty => exact algebraicIndependent_empty_type
  | last each => exact old.independent fixed each
  | step each lt _ ih =>
    apply AlgebraicIndependent.sumElim_iff.mpr
    refine ⟨old.independent fixed each,?_⟩
    rw [← IntermediateField.algebraicIndependent_adjoin_iff]
    exact ih (old.next lt each)
end OddZeta.V3.Symplectic

#lint+ docBlameThm
