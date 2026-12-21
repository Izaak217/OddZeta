module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDualFrame
public import OddZeta.V3.GeneralMotionSymplecticCuts
public import OddZeta.V3.GeneralMotionSymplecticLift
public import OddZeta.V3.CompactSeparation

/-! # Compact separation from raw arithmetic data · v3.0.0

The finite-index condition involves only the new compact arithmetic
projection. The old system is supplied through its actual matrix actions
on a filtered space. All simultaneous tangent lifts and cuts are derived.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp T slide slide_apply slide_mem)

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W}

variable {K V : Type} [Field K] [Algebra ℚ_[2] K] [AddCommGroup V] [Module K V]
    {P : Form K V}

variable {Γ : Type} [Group Γ] {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)} {H : Subgroup Γ}
    {ρ : H →* End K V}

variable [CharZero K] [FiniteDimensional K V] [IsAlgClosed K] {g : ℕ}
    {A U ι : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup U] [Module K U] [Fintype ι]
    {σ : H →* A} {Q : A →ₐ[K] End K U} {R : ι → Smaller K σ g}

namespace DyadicMark

variable (M : DyadicMark B₀ Λ Φ P ρ)

include M in
/-- Full compact motion in the polynomial fibre at the old identity,
for every finite restriction. -/
theorem separation (B : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0) (hH : H.index ≠ 0)
    (dim : finrank K V = 2*g) (nd : Compact.Perfect P) (F : Flag R Q)
    (sim : ∀ k, ∃ c : Kˣ, ∀ x y, P.ψ (ρ k x) (ρ k y) = (c:K) * P.ψ x y) :
    Separation σ ρ (Sp P) := by
  obtain ⟨b⟩ := dual_frame nd
  let D := M.joint σ B index hH
  exact Compact.separation (D := D) b ((Fintype.card_fin _).trans dim)
    nd (F.cuts rfl F.depth) F.fibre sim

end DyadicMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
