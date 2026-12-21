module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticMarked
public import OddZeta.V3.GeneralMotionSymplecticJoint

/-! # Lie separation and the actual marked quotient · v3.0.0

The contribution of a new symplectic factor is obtained from the
joint Lie projection and its bounded filtration. The representation
and comparison are over the same marked rational quotient.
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

namespace MarkedBasis

variable {I C Γ : Type} [Fintype I] [DecidableEq I] [Fintype C] [Group Γ]
    [FiniteDimensional ℚ V₀] [FiniteDimensional K V] [IsAlgClosed K]
    (M : MarkedBasis P₀ P I) {N : ℕ} (E : Frame (M.rational N) (Sp P₀) C)

/-- The action on the extended rational quotient for any group
of similitudes of the marked compact space. -/
def representation (nd : Perfect P) (ρ : Γ →* End K V)
    (sim : ∀ t, ρ t ∈ Similitudes P) : Γ →* End K (C → K) :=
  E.representation ρ (M.kernel E nd) (fun t => Form.family_shift M.b M.unit N (ρ t))
    (fun t _ hm => sim_mul hm (sim t))

/-- Reading at the marked identity after the quotient action gives the actual
reduced column at every group element. -/
theorem orbit (nd : Perfect P) (ρ : Γ →* End K V) (sim : ∀ t, ρ t ∈ Similitudes P)
    (t : Γ) (i : C) :
    (∑ j, M.representation E nd ρ sim t (Pi.single i 1) j * E.reduced (M.extended N) 1 j) =
      E.reduced (M.extended N) (ρ t) i :=
  E.orbit ρ (M.spread nd N le_rfl) (M.kernel E nd)
    (fun t => Form.family_shift M.b M.unit N (ρ t))
    (fun t _ hm => sim_mul hm (sim t)) (sp_subset P (fun _ _ => rfl)) t i

variable {A B L : Type} [Ring A] [Algebra K A] [Fintype B] [AddCommGroup L] [Module K L]
    {J₀ : Type} [Fintype J₀] [LinearOrder J₀] {H : Subgroup Γ} {σ : H →* A} {ρ : H →* End K V}
    {D : Compact.Joint P L} {U : Submodule K L} {g : ℕ}
    {r : Γ → B → K} {u : Γ → C → K}

/-- The Lie-algebra separation and the marked matrix comparison suffice for the
joint coefficient and compact cyclicity test on each arithmetic restriction. -/
theorem joint (F : Compact.Frame P J₀) (dim : Fintype.card J₀ = 2*g)
    (nd : Perfect P) (cut : D.Cuts g U)
    (ht : ∀ z ∈ U, Compact.Tangent K (σ.prod ρ) (0,D.pr z))
    (sim : ∀ k, ρ k ∈ Similitudes P) (old : Period.Cyclic H r)
    (hr : Read H σ r) (hu : ∀ k : H, u k.val = E.reduced (M.extended N) (ρ k)) :
    Period.Cyclic H (fun t (i : B × C) => r t i.1 * u t i.2) :=
  E.joint_cyclic (Compact.separation F dim nd cut ht sim) (M.contains N) old hr hu

end MarkedBasis
end OddZeta.V3.Symplectic

#lint+ docBlameThm
