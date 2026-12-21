module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSupports
public import OddZeta.V3.GeneralMotionSymplecticMarkedSource

/-! # The new comparison before adjoining any old row · v3.0.0

The pure quotient, relative moments and finite arithmetic markings
are independent of the old coefficient list. The single projected
open image occurs inside the new source.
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

/-- A single moment bound for a new genus. The comparison can be
chosen before the old denominator and its profile. -/
structure Layer (T : RowTheory Γ K) (F : Type) [Field F] [Algebra F ℂ]
    (g : ℕ) (x : U → ℂ) (y : Affine I J → ℂ) (n : ℕ) where
  /-- Compact raw words. -/
  D : Type
  /-- There are finitely many. -/
  [finD : Fintype D]
  /-- Degrees before homogenizing. -/
  degree : D → ℕ
  /-- Rational compact homology. -/
  V₀ : Type
  /-- Addition. -/
  [addV : AddCommGroup V₀]
  /-- Rational structure. -/
  [modV : Module ℚ V₀]
  /-- Rational compact words. -/
  R : Words ℚ V₀ degree
  /-- Rational compact locus. -/
  S₀ : Set (End ℚ V₀)
  /-- Labels of the quotient basis. -/
  C : Type
  /-- The quotient has finite dimension. -/
  [finC : Fintype C]
  /-- Rational lifts of the quotient. -/
  E : Frame R S₀ C
  /-- Numerical comparison on a compact cell. -/
  cell : Cell R S₀ F n x
  /-- Compact quotient translates. -/
  u : Γ → C → K
  /-- Path translates. -/
  v : Γ → Affine I J → K
  /-- The pure quotient comparison. -/
  pure : T.presented C u (E.reduced cell.W cell.base)
  /-- The relative comparison with boundary normalized to one. -/
  relative : T.presented (Powers (Affine I J) n) (moments n ∘ v) (moments n y)
  /-- Tensor product of comparisons. -/
  pair : PairClosed T
  /-- The geometry of this factor after any further finite extension.
  None of its inputs refers to an old row. -/
  source : ∀ H : Subgroup Γ, H.index ≠ 0 →
    ∃ L : Subgroup Γ, L ≤ H ∧ L.index ≠ 0 ∧ Nonempty (Source g L E u v)

attribute [instance] Layer.finD Layer.addV Layer.modV Layer.finC

namespace Layer

variable [IsAlgClosed K] (X : Layer T F g x y n)

/-- A common finite field for both the raw profile and the new
geometry suffices for every test subgroup. -/
theorem common (old : Covered g r) (H : Subgroup Γ) (hH : H.index ≠ 0) :
    ∃ L : Subgroup Γ, L ≤ H ∧ L.index ≠ 0 ∧ Nonempty (Profile g L r) ∧
      ∃ P : Place L X.E r X.u X.v, P.Size g := by
  obtain ⟨H₀,h₀,hfin,⟨Y⟩⟩ := old.common H hH
  obtain ⟨L,hL,hf,⟨S⟩⟩ := X.source H₀ hfin
  exact ⟨L,hL.trans h₀,hf,⟨Y.restrict hL⟩,S.place hf (Y.restrict hL)⟩

/-- The joint row is cyclic on every finite restriction. -/
theorem cyclic [Fintype B] (old : Covered g r)
    (hr : ∀ H : Subgroup Γ, H.index ≠ 0 → Cyclic H r) (H : Subgroup Γ) (hH : H.index ≠ 0) :
    Cyclic H (joined r X.u X.v n) := by
  obtain ⟨L,hL,hf,_,P,_⟩ := X.common old H hH
  exact cyclic_up hL (P.cyclic (hr L hf) n)

/-- At the next genus, the joint raw profile is available on one
finite-index subgroup and all its further restrictions. -/
theorem covered (old : Covered g r) (lt : g < h) :
    Covered h (joined r X.u X.v n) := by
  obtain ⟨L,_,hf,⟨Y⟩,P,sz⟩ := X.common old ⊤ (by simp)
  exact ⟨L,hf,⟨P.next Y sz lt n⟩⟩

end Layer
end OddZeta.V3.Symplectic

#lint+ docBlameThm
