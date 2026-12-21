module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatTower

/-! # A finite test across the entire increasing tower · v3.0.0

All group, coefficient and comparison data can depend on the
finite test. They are held fixed throughout that one tower.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

variable {A : Type*} {x : A → ℂ} [NeZero N]

/-- An embedding of a finite requested subfamily into a tower.
Only the comparison and geometric inputs are assumed. -/
structure Test (B : IntermediateField ℚ ℂ) (N : ℕ) [NeZero N] (x : A → ℂ) where
  /-- Arithmetic group at the chosen field of definition. -/
  Γ : Type
  /-- Group law. -/
  [group : Group Γ]
  /-- The algebraically closed scalar comparison field. -/
  K : Type
  /-- Field operations. -/
  [field : Field K]
  /-- The dyadic scalar embedding. -/
  [alg : Algebra ℚ_[2] K]
  /-- Characteristic zero. -/
  [char : CharZero K]
  /-- Algebraic closure of the local coefficient field. -/
  [closed : IsAlgClosed K]
  /-- The common row comparison. -/
  T : RowTheory Γ K
  /-- Fixed lines on admissible presentations. -/
  fixed : T.FixedLine
  /-- Simultaneous coefficient lists on the Fermat level. -/
  data : Available T B N
  /-- Independent numerator sublist. -/
  S : Selection N
  /-- First compact genus. -/
  g : ℕ
  /-- Labels of the full finite table. -/
  J : Type
  /-- All selected chart values. -/
  v : J → ℂ
  /-- Individual new comparisons in increasing genus. -/
  tower : Tower T (S.base B) g v
  /-- No repetitions of labels are introduced in the subfamily. -/
  pick : A ↪ J
  /-- The comparison coordinates have the prescribed actual values. -/
  read : v ∘ pick = x

/-- A single finite test covers all complete periods of its level. -/
theorem Test.independent (X : Test B N x) (hN : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) :
    AlgebraicIndependent (full B N) x := by
  let _ := X.group
  let _ := X.field
  let _ := X.alg
  let _ := X.char
  let _ := X.closed
  rw [← X.read]
  exact (X.S.over_full hN hp X.data X.fixed X.tower).comp X.pick X.pick.injective

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
