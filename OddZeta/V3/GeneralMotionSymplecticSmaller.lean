module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticImageSpan
public import OddZeta.V3.CompactTriangle

/-! # Compact projections in the old arithmetic image · v3.0.0

A smaller factor need not be a quotient of the full ambient matrix
algebra. Linear readout on the original group ensures multiplicativity
on its linear span.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

/-- An old compact factor in marked coordinates of smaller genus. -/
structure Smaller (K : Type) [Field K] [Algebra K A] (σ : G →* A) (g : ℕ) where
  /-- Genus of the old compact factor. -/
  h : ℕ
  /-- The induction order uses strictly smaller genera. -/
  lt : h < g
  /-- Compact homology. -/
  W : Type
  /-- Additive structure. -/
  [addW : AddCommGroup W]
  /-- Scalar structure. -/
  [modW : Module K W]
  /-- A basis in dimension twice the genus. -/
  basis : Basis (Fin (2*h)) K W
  /-- The compact intersection form. -/
  form : Form K W
  /-- Nondegeneracy on compact homology. -/
  nd : Perfect form
  /-- Actual group representation on this compact factor. -/
  action : G →* End K W
  /-- Similitude property on arithmetic elements. -/
  sim : ∀ s, ∃ c : K, ∀ x y, form.ψ (action s x) (action s y) = c * form.ψ x y
  /-- The linear projection in the old representation. -/
  pr : A →ₗ[K] End K W
  /-- Compatibility required only on the original group image. -/
  read : ∀ s, pr (σ s) = action s

attribute [instance] Smaller.addW Smaller.modW

namespace Smaller

variable {g : ℕ} (D : Smaller K σ g)

/-- The basis supplies the finite-dimensional instance. -/
instance finite : FiniteDimensional K D.W := Module.Finite.of_basis D.basis

/-- The projection is multiplicative on the linear span of the image. -/
theorem mul {x y : A} (hx : x ∈ imageSpan K σ) (hy : y ∈ imageSpan K σ) :
    D.pr (x*y) = D.pr x * D.pr y := by
  refine imageSpan_induction (p := fun a => D.pr (a*y) = D.pr a * D.pr y)
    (fun s => ?_) ?_ ?_ ?_ hx
  · refine imageSpan_induction (p := fun b => D.pr (σ s*b) = D.pr (σ s) * D.pr b)
      (fun t => ?_) ?_ ?_ ?_ hy
    · rw [← map_mul,D.read,D.read,D.read,map_mul]
    · rw [mul_zero,map_zero,mul_zero]
    · intro a b ha hb
      rw [mul_add,map_add,map_add,ha,hb,mul_add]
    · intro c a ha
      rw [mul_smul_comm,map_smul,map_smul,ha,mul_smul_comm]
  · rw [zero_mul,map_zero,zero_mul]
  · intro a b ha hb
    rw [add_mul,map_add,map_add,ha,hb,add_mul]
  · intro c a ha
    rw [smul_mul_assoc,map_smul,map_smul,ha,smul_mul_assoc]

/-- In particular the projection respects commutators of old components
of simultaneous tangents. -/
theorem old_comm [CharZero K] {V : Type} [AddCommGroup V] [Module K V]
    {P : Form K V} {ρ : G →* End K V} (z w : jointLie P σ ρ) :
    D.pr (jointLie.old P σ ρ (jointLie.bracket z w)) =
      Compact.comm (D.pr (jointLie.old P σ ρ z)) (D.pr (jointLie.old P σ ρ w)) := by
  rw [jointLie.old_bracket,map_sub,D.mul (jointLie.old_mem z) (jointLie.old_mem w),
    D.mul (jointLie.old_mem w) (jointLie.old_mem z)]
  rfl

end Smaller
end OddZeta.V3.Symplectic

#lint+ docBlameThm
