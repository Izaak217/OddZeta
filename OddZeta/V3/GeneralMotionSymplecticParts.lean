module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticBundle
public import OddZeta.V3.GeneralMotionSymplecticFlag

/-! # The compact quotient in a relative flag · v3.0.0

The first grade consists of path boundaries, the middle grade is a direct
sum of copies of the original compact action, and the final grade consists
of punctures.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}
    {P : Form K V}

namespace Bundle

/-- All boundaries have been set to zero. -/
def closedPart (K V J : Type) [Field K] [AddCommGroup V] [Module K V] [LinearOrder J] :
    Submodule K (Bundle K V J) where
  carrier := {z | ∀ j : J, (z.2 j).1 = 0}
  zero_mem' := fun _ => rfl
  add_mem' hx hy := fun j => by
    rw [Prod.snd_add,Pi.add_apply,Prod.fst_add,hx j,hy j,add_zero]
  smul_mem' c _ hx := fun j => by
    rw [Prod.smul_snd,Pi.smul_apply,Prod.smul_fst,hx j,smul_zero]

/-- Only the closed puncture coordinates remain. -/
def puncturePart (K V J : Type) [Field K] [AddCommGroup V] [Module K V] [LinearOrder J] :
    Submodule K (Bundle K V J) where
  carrier := {z | z ∈ closedPart K V J ∧ z.1 = 0 ∧ ∀ j : J, (z.2 j).2.1 = 0}
  zero_mem' := ⟨(closedPart K V J).zero_mem,rfl,fun _ => rfl⟩
  add_mem' hx hy := by
    refine ⟨(closedPart K V J).add_mem hx.1 hy.1,?_,fun j => ?_⟩
    · rw [Prod.fst_add,hx.2.1,hy.2.1,add_zero]
    · rw [Prod.snd_add,Pi.add_apply,Prod.snd_add,Prod.fst_add,hx.2.2 j,hy.2.2 j,add_zero]
  smul_mem' c _ hx := by
    refine ⟨(closedPart K V J).smul_mem c hx.1,?_,fun j => ?_⟩
    · rw [Prod.smul_fst,hx.2.1,smul_zero]
    · rw [Prod.smul_snd,Pi.smul_apply,Prod.smul_snd,Prod.smul_fst,hx.2.2 j,smul_zero]

/-- Put the same compact operator in all closed-row middle positions. -/
def middle (J : Type) [LinearOrder J] : End K V →ₗ[K] End K (Bundle K V J) where
  toFun L :=
    { toFun := fun z => (L z.1,fun j => (0,L (z.2 j).2.1,0))
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
  map_add' := fun L M => by ext <;> simp
  map_smul' := fun c L => by ext <;> simp

/-- Projection to the compact action on the first direct summand. -/
def project (K V J : Type) [Field K] [AddCommGroup V] [Module K V] [LinearOrder J] :
    End K (Bundle K V J) →ₗ[K] End K V where
  toFun L := (LinearMap.fst K V _).comp (L.comp (LinearMap.inl K V _))
  map_add' := fun L M => by ext; simp
  map_smul' := fun c L => by ext; simp

end Bundle
end OddZeta.V3.Symplectic

#lint+ docBlameThm
