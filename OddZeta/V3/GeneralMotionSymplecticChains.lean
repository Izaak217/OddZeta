module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSpace
import Mathlib.Tactic.Abel

/-! # The branch-point bridge and the unit pole path · v3.0.0

Both the finite branch base point and infinity are fixed by the
involution. Averaging a chain between them kills its compact Galois
displacement. Subtracting the involuted endpoint path then gives a
dual chain with the exact required boundary and displacement.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

/-- The simultaneous relative system of the endpoint and conjugate paths. -/
structure Chains (ρ : Γ →* End K V) (p : Γ → J → V) where
  /-- The simultaneous compact relative homology. -/
  Y : Type
  /-- Its additive group. -/
  [add : AddCommGroup Y]
  /-- Its coefficient space. -/
  [space : Module K Y]
  /-- Injection of absolute compact cycles. -/
  incl : V →ₗ[K] Y
  /-- Injectivity in the relative exact sequence. -/
  faithful : Function.Injective incl
  /-- Arithmetic action on relative homology. -/
  act : Γ →* End K Y
  /-- Hyperelliptic involution. -/
  inv : End K Y
  /-- The chain from the chosen branch point to infinity. -/
  base : Y
  /-- The original endpoint paths. -/
  path : J → Y
  /-- Equivariance of the absolute subspace. -/
  compact : ∀ g v, act g (incl v) = incl (ρ g v)
  /-- The involution negates each compact vector. -/
  negative : ∀ v, inv (incl v) = -incl v
  /-- The involution is defined over the chosen field. -/
  commute : ∀ g, Commute (act g) inv
  /-- The two branch points are defined over that field. -/
  base_act : ∀ g, ∃ v, act g base = base + incl v
  /-- The actual compact displacement of the chosen lifts. -/
  displacement : ∀ g j, act g (path j) = path j + incl (p g j)

attribute [instance] Chains.add Chains.space

namespace Chains

variable (C : Chains ρ p)

/-- The involution commutes with the arithmetic action on relative classes. -/
theorem equiv (g : Γ) (v : C.Y) : C.act g (C.inv v) = C.inv (C.act g v) := by
  rw [← mul_apply_eq_comp,(C.commute g).eq,mul_apply_eq_comp]

/-- The invariant average of a branch-to-branch chain. -/
def bridge : C.Y := (2 : K)⁻¹ • (C.base + C.inv C.base)

/-- The bridge contributes no compact displacement for any arithmetic element. -/
theorem bridge_fixed (g : Γ) : C.act g C.bridge = C.bridge := by
  obtain ⟨v,hv⟩ := C.base_act g
  rw [bridge,map_smul,map_add,C.equiv,hv,map_add C.inv,C.negative]
  congr 1
  abel

/-- The relative class of the path from the involuted point to infinity. -/
def dual (j : J) : C.Y := C.bridge - C.inv (C.path j)

/-- The displacement is the original marked vector, without a factor of two. -/
theorem unit (g : Γ) (j : J) :
    C.act g (C.dual j) = C.dual j + C.incl (p g j) := by
  rw [dual,map_sub,C.bridge_fixed,C.equiv,C.displacement,map_add C.inv,C.negative]
  abel

include C in
/-- The marked compact displacements satisfy the crossed law on the entire group. -/
theorem crossed (g h : Γ) (j : J) :
    p (g*h) j = p g j + ρ g (p h j) := by
  apply C.faithful
  apply add_left_cancel (a := C.path j)
  rw [← C.displacement,map_mul,mul_apply_eq_comp,C.displacement,map_add,C.displacement,
    C.compact,add_assoc,← map_add]

end Chains
end OddZeta.V3.Symplectic

#lint+ docBlameThm
