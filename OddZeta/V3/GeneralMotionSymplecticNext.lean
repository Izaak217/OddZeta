module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticProfileRestrict
public import OddZeta.V3.GeneralMotionSymplecticPlace

/-! # Passing a marked place to the following coefficient test · v3.0.0

A compact extension of genus h becomes an admissible old factor only
at a strictly larger genus. The preceding raw realization and the new
compact and relative columns are kept in their original coordinates.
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

variable {C I J D V₀ : Type} [LinearOrder J] [Fintype I] [Fintype J]
    [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    [Algebra ℚ_[2] K] [CharZero K] {degree : D → ℕ} {R : Words ℚ V₀ degree}
    {S₀ : Set (End ℚ V₀)} {E : Frame R S₀ C}
    {u : Γ → C → K} {v : Γ → Affine I J → K}

attribute [local instance] Place.addV Place.modV Place.fdV

namespace Place

variable (X : Place H E r u v)

/-- Record the dimension and normalization when reusing the marked
place as a compact factor at a later stage. -/
structure Size (h : ℕ) (X : Place H E r u v) : Prop where
  /-- Compact homology has dimension twice the genus. -/
  dim : finrank K X.V = 2*h
  /-- The compact form is perfect. -/
  nd : Perfect X.P
  /-- The Tate line agrees with the similitude multiplier. -/
  sim : ∀ s x y, X.P.ψ (X.ρ s x) (X.ρ s y) = (X.τ s : K) * X.P.ψ x y

omit [Fintype I] [CharZero K] in
/-- Whenever at least one endpoint was chosen the multiplier follows
from the actual relative pairing as well. -/
theorem size_of_point (dim : finrank K X.V = 2*h) (nd : Perfect X.P) (j : J) : Size h X :=
  ⟨dim,nd,fun s => X.G.absolute s j ⟨j,le_refl _⟩⟩

/-- Propagate every coefficient coordinate through the new marked
place, using the same geometry that supplied joint cyclicity. -/
def next (old : Profile h H r) (size : Size h X) (lt : h < g) (N : ℕ) :
    Profile g H (joined r u v N) :=
  old.extend E X.G X.e X.chart size.dim lt size.nd size.sim X.pure X.marked N

end Place
end OddZeta.V3.Symplectic

#lint+ docBlameThm
