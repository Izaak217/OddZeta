module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticLocus

/-! # Compact quotient comparison from a Gram matrix · v3.0.0

The entries and the normalized multiplier are read in rational and
extended bases. A common change of Tate basis gives all comparison,
base change and polynomial density statements for the compact quotient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

open scoped Classical

/-- The marked bases for a single extension of the compact realization. -/
structure MarkedBasis (P₀ : Form ℚ V₀) (P : Form K V) (I : Type) where
  /-- Rational basis of compact homology. -/
  b₀ : Basis I ℚ V₀
  /-- Extended basis, in the same order. -/
  b : Basis I K V
  /-- Scalar change of the Tate basis. -/
  a : K
  /-- The change is invertible. -/
  nonzero : a ≠ 0
  /-- Gram matrices in the two markings. -/
  gram : ∀ i j, P.ψ (b i) (b j) = a * (P₀.ψ (b₀ i) (b₀ j) : K)
  /-- First rational direction of the multiplier formula. -/
  x₀ : V₀
  /-- Second rational direction of the multiplier formula. -/
  y₀ : V₀
  /-- The rational directions have pairing one. -/
  unit₀ : P₀.ψ x₀ y₀ = 1
  /-- First extended direction of the multiplier formula. -/
  x : V
  /-- Second extended direction of the multiplier formula. -/
  y : V
  /-- The extended directions have pairing one. -/
  unit : P.ψ x y = 1

namespace MarkedBasis

variable {I : Type} [Fintype I] [DecidableEq I] [FiniteDimensional K V] [FiniteDimensional ℚ V₀]
    (M : MarkedBasis P₀ P I)

/-- The rational matrix word family for the given bound. -/
abbrev rational (N : ℕ) := P₀.family M.b₀ M.x₀ M.y₀ N

/-- The matching matrix word family over the comparison field. -/
abbrev extended (N : ℕ) := P.family M.b M.x M.y N

/-- Matching of all padded words on the rational compact matrices. -/
theorem contains (N : ℕ) :
    Contains (M.rational N) (Sp P₀) (M.extended N) (Sp P) :=
  (RationalMark.ofBasis M.b₀ M.b M.a M.nonzero M.gram).contains
    (RationalMark.matches_family M.b₀ M.b M.nonzero M.gram M.unit₀ M.unit N)

variable [IsAlgClosed K]

/-- The spread to any nondegenerate similitude cell in marked coordinates. -/
def spread (nd : Perfect P) (N : ℕ) {Ω : Set (End K V)} (sim : Ω ⊆ Similitudes P) :
    Spread (M.rational N) (Sp P₀) (M.extended N) Ω :=
  (RationalMark.ofBasis M.b₀ M.b M.a M.nonzero M.gram).spread nd
    (RationalMark.matches_family M.b₀ M.b M.nonzero M.gram M.unit₀ M.unit N)
    (fun _ hm => sim hm)

variable {C : Type} [Fintype C] {N : ℕ} (E : Frame (M.rational N) (Sp P₀) C)

/-- No extra identities appear after passing to the whole similitude group. -/
theorem kernel (nd : Perfect P) :
    (M.extended N).relations (Similitudes P) = LinearMap.ker (E.projectK K) :=
  E.compare_kernel (M.spread nd N le_rfl) (M.contains N) (sp_negative P) one_ne_zero
    (fun m hm => by rw [one_smul]; exact sp_subset P hm)

end MarkedBasis
end OddZeta.V3.Symplectic

#lint+ docBlameThm
