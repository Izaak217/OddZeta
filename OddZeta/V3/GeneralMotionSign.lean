module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusParity

/-! # The sign test over an arbitrary old action · v3.0.0

Only the pure and old projections occur in this test. The inverse
old coordinates are retained explicitly so no division by a
determinant is needed when specializing commutators.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

/-- Polynomial closure of the old and pure image at the old identity
and the negative identity of the pure system. -/
def SignOver (σ : Γ →* A) (ρ : Γ →* End K V) : Prop :=
  ∀ f : A × A × End K V → K, Regular f →
    (∀ h, f (σ h,σ h⁻¹,ρ h) = 0) → f (1,1,-1) = 0

/-- A direct sum of copies of a pure representation. -/
structure Copies (ρ : Γ →* End K V) (R : Γ →* End K X) where
  /-- The linear extension of the copy action. -/
  op : End K V →ₗ[K] End K X
  /-- The identity on all the copies. -/
  unit : op 1 = 1
  /-- Agreement with the given arithmetic action. -/
  action : ∀ g, op (ρ g) = R g

/-- The kernel of the compact and Tate actions, allowing arbitrary old coordinates. -/
def pureKernel (ρ : Γ →* End K V) (τ : Γ →* Kˣ) : Subgroup Γ := ρ.ker ⊓ τ.ker

/-- Spanning on the arithmetic kernel alone. -/
def KernelSpan (ρ : Γ →* End K V) (τ : Γ →* Kˣ) (x : Γ → X) : Prop :=
  Submodule.span K (Set.range (fun g : pureKernel ρ τ => x g.val)) = ⊤
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
