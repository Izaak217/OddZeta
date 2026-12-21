module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticJoinedRead
public import OddZeta.V3.GeneralMotionSymplecticProductFlag

/-! # Raw coefficient data for induction by genus · v3.0.0

An arithmetic profile records the original matrices before tensor
products, polynomial substitutions and subquotients. Every row is
read by regular functions on those matrices.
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

/-- A raw realization of a coefficient row with all compact genera
strictly smaller than the indicated bound. -/
structure Profile (g : ℕ) (H : Subgroup Γ) (r : Γ → B → K) where
  /-- Ambient algebra for the old matrices. -/
  A : Type
  /-- Addition and multiplication in the old algebra. -/
  [ring : Ring A]
  /-- Local coefficients. -/
  [alg : Algebra K A]
  /-- Only finitely many matrices occur in a coefficient test. -/
  [fd : FiniteDimensional K A]
  /-- Actual old arithmetic action. -/
  raw : H →* A
  /-- Readout of all old columns on the subgroup. -/
  read : Read H raw r
  /-- Indices of smaller compact factors. -/
  L : Type
  /-- Only finitely many factors occur. -/
  [fin : Fintype L]
  /-- All the compact representations and their projections. -/
  blocks : L → Smaller K raw g
  /-- The filtered representation space. -/
  U : Type
  /-- Additive structure on the filtered space. -/
  [addU : AddCommGroup U]
  /-- Scalar structure on the filtered space. -/
  [modU : Module K U]
  /-- The ambient algebra acts on this space. -/
  act : A →ₐ[K] End K U
  /-- All graded pieces of the original representation. -/
  flag : Flag blocks act

attribute [instance] Profile.ring Profile.alg Profile.fd Profile.fin Profile.addU Profile.modU

namespace Profile

variable {C I J V : Type} [LinearOrder J] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {P : Form K V}
    {ρ : H →* End K V} {τ : H →* Kˣ} {p : H → J → V}
    {u : Γ → C → K} {v : Γ → Affine I J → K}
    {D V₀ : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    (E : Frame R S₀ C) {W : Words K V degree}

/-- Pass to the entire enlarged coefficient row at the next genus.
This uses the original group on the direct sum, so no independence
of different projections is needed. -/
def extend (X : Profile h H r) (G : Geometry P ρ τ p) (e : V ≃ₗ[K] (I → K))
    (chart : Charts K I J) (dim : finrank K V = 2*h) (lt : h < g)
    (nd : Perfect P) (sim : ∀ s x y, P.ψ (ρ s x) (ρ s y) = (τ s : K) * P.ψ x y)
    (hu : ∀ s : H, u s.val = E.reduced W (ρ s))
    (hv : ∀ s : H, v s.val = G.column e chart s) (N : ℕ) :
    Profile g H (joined r u v N) where
  A := X.A × End K (Bundle K V J)
  raw := X.raw.prod G.bundle
  read := joined_read E G e chart X.read hu hv N
  L := X.L ⊕ Unit
  blocks := productBlocks X.blocks (G.bundleFactors dim lt nd sim) lt.le
  U := X.U × Bundle K V J
  act := productAction X.act (AlgHom.id K _)
  flag := X.flag.productFlag lt.le (G.bundleFlag dim lt nd sim)

end Profile
end OddZeta.V3.Symplectic

#lint+ docBlameThm
