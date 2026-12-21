module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFlagSeparation

/-! # Flags after a further finite extension · v3.0.0

The old graded action may acquire commuting characters only after
adjoining roots of unity. We impose the flag on a smaller arithmetic
subgroup and pass only the tangent test back to the original group.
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

open Compact (Tangent)

/-- Tangency to the smaller arithmetic image implies tangency to the
larger one, since the polynomial tests for the larger group are fewer. -/
theorem tangent_larger {K A G D : Type} [Field K] [Ring A] [Algebra K A] [Group G] [Group D]
    (r : G →* A) (i : D →* G) {v : A} (h : Tangent K (r.comp i) v) : Tangent K r v :=
  fun f hf hz p hp => h f hf (fun g => hz (i g)) p hp

namespace DyadicMark

variable (M : DyadicMark B₀ Λ Φ P ρ) {H' : Subgroup Γ}

/-- Restrict the marked representation while keeping the same lattice,
pairing and Tate normalization. -/
def restrict (le : H' ≤ H) : DyadicMark B₀ Λ Φ P (ρ.comp (Subgroup.inclusion le)) where
  vec := M.vec
  scale := M.scale
  spans := M.spans
  factor := M.factor
  nonzero := M.nonzero
  pairing := M.pairing
  action := fun s => M.action (Subgroup.inclusion le s)

variable [CharZero K] [FiniteDimensional K V] [IsAlgClosed K] {g : ℕ}
    {A U ι : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup U] [Module K U] [Fintype ι]
    {σ : H →* A} {Q : A →ₐ[K] End K U}

include M in
/-- A flag after any further finite restriction already gives the full
polynomial compact fibre for the original group. No commutativity is
claimed before making that restriction. -/
theorem refined (B : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0) (le : H' ≤ H) (hH' : H'.index ≠ 0)
    (dim : finrank K V = 2*g) (nd : Compact.Perfect P)
    {R : ι → Smaller K (σ.comp (Subgroup.inclusion le)) g} (F : Flag R Q)
    (sim : ∀ k, ∃ c : Kˣ, ∀ x y, P.ψ (ρ k x) (ρ k y) = (c:K) * P.ψ x y) :
    Separation σ ρ (Sp P) := by
  obtain ⟨b⟩ := dual_frame nd
  let D := (M.restrict le).joint (σ.comp (Subgroup.inclusion le)) B index hH'
  refine Compact.separation (D := D) b ((Fintype.card_fin _).trans dim)
    nd (F.cuts rfl F.depth) ?_ sim
  intro z hz
  exact tangent_larger (σ.prod ρ) (Subgroup.inclusion le) (F.fibre z hz)

end DyadicMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
