module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionStep
public import OddZeta.V3.GeneralMotionProjection
import Mathlib.Tactic.Abel

/-! # Dynamics of the original coefficient and relative systems · v3.0.0

The compact extension and the puncture extension are kept in
the same action. The scalar on central coordinates is the Tate
multiplier. It enters the similitude law on the bilinear term,
including away from the pure kernel.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- The product laws of the two relative layers. -/
structure Dynamics (ρ : Γ →* End K X) (τ : Γ →* Kˣ) (x : Γ → X) (z : Γ → Z)
    (B : X →ₗ[K] X →ₗ[K] Z) : Prop where
  /-- Equivariance of the cross term with values in the Tate direction. -/
  sim : ∀ g v y, B (ρ g v) (ρ g y) = (τ g : K) • B v y
  /-- The affine compact displacement is crossed. -/
  first : Crossed ρ x
  /-- The next layer includes the pairing against the moved compact vector. -/
  second : ∀ g h, z (g*h) = z g + (τ g : K) • z h + B (x g) (ρ g (x h))

/-- The simultaneous orbit, using original coefficient elements. -/
def orbit (σ : Γ →* A) (x : Γ → X) (z : Γ → Z) (g : Γ) : Point A X Z :=
  (σ g,x g,z g)

/-- The substitution supplied by an actual element of the group. -/
def actual (σ : Γ →* A) (ρ : Γ →* End K X) (τ : Γ →* Kˣ)
    (x : Γ → X) (z : Γ → Z) (g : Γ) : Step K A X Z :=
  ⟨σ g,ρ g,τ g,x g,z g⟩

namespace Dynamics

variable {ρ : Γ →* End K X} {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} (D : Dynamics ρ τ x z B) (σ : Γ →* A)

include D

omit [Algebra K A] in
/-- Actual elements act by similitudes. -/
theorem actual_sim (g : Γ) : (actual σ ρ τ x z g).Sim B := D.sim g

/-- Every actual left substitution preserves the identities of the orbit. -/
theorem allowed (g : Γ) : Allowed K (orbit σ x z) ((actual σ ρ τ x z g).act B) := by
  intro f _ h k
  have he := h (g*k)
  rw [orbit,map_mul,D.first,D.second] at he
  exact he

/-- The displacement of the identity vanishes. -/
theorem first_one : x 1 = 0 := by
  have he := D.first 1 1
  rw [one_mul,map_one,one_apply_eq_self] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

/-- The central reading also vanishes at the identity. -/
theorem second_one : z 1 = 0 := by
  have he := D.second 1 1
  rw [one_mul,map_one,Units.val_one,one_smul,D.first_one,map_zero,LinearMap.zero_apply,
    add_zero] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

/-- The inverse relation for first coordinates. -/
theorem inverse (g : Γ) : ρ g (x g⁻¹) = -x g := by
  have he := D.first g g⁻¹
  rw [mul_inv_cancel,D.first_one] at he
  exact eq_neg_of_add_eq_zero_right he.symm

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
