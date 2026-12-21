module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionCommutator
public import OddZeta.V3.GeneralMotionFreedom
public import OddZeta.V3.GeneralMotionMarking

/-! # Joint freedom over the original coefficient action · v3.0.0

The common group may already be an arbitrary finite restriction.
Only the geometric point criterion is required on the marked product.
Scalar extension is performed after using the dyadic Kummer map and
the endomorphism theorem over the restricted number field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module
open Frobenius (Scale Signed Path Homogeneous band)

variable {Γ K A X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    {ρ : Γ →* End K X} {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} {σ : Γ →* A} {W : Scale K}
    {γ : Γ} {s : A} {v : X}

variable {R I : Type} [Fintype R] [Fintype I] [Algebra ℚ_[2] K]
    [CharZero K] [IsAlgClosed K] [FiniteDimensional K X] {P : Arithmetic Γ R I}

/-- All compact displacements lift above the old identity. -/
theorem first_full (D : Dynamics ρ τ x z B) (M : Marking P ρ x)
    (hi : LinearIndependent ℤ P.points)
    (hr : Homogeneous W (ρ γ) (-1)) (ht : (τ γ : K) ∈ band W 1)
    (old : Path W (fun n => (σ γ)^n) s) (central : ∀ g, s * σ g * s = σ g) :
    Translation.first B (orbit σ x z) = ⊤ := by
  obtain ⟨v,hv,hspan⟩ := M.fixed γ hr hi
  have hs := D.parity_allowed hv hr ht old
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact D.displacement hs central g

/-- Joint density of both layers in each fibre above the original representations.
The sign of a single good Frobenius suffices for every old translate. -/
theorem joint_density (D : Dynamics ρ τ x z B) (M : Marking P ρ x)
    (hi : LinearIndependent ℤ P.points)
    (hr : Homogeneous W (ρ γ) (-1)) (ht : (τ γ : K) ∈ band W 1)
    (old : Path W (fun n => (σ γ)^n) s) (central : ∀ g, s * σ g * s = σ g)
    (hb : FullBracket B) {f : Point A X Z → K} (hf : Regular f)
    (hz : ∀ g, f (orbit σ x z g) = 0) (g : Γ) (v : X) (w : Z) :
    f (σ g,v,w) = 0 :=
  Translation.density (first_full D M hi hr ht old central) hb hf hz g v w
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
