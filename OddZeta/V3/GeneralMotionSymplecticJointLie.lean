module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticTangents
public import OddZeta.V3.CompactJoint

/-! # The simultaneous compact tangent subspace · v3.0.0

Take the inverse image of the infinitesimal symplectic condition
inside the actual joint tangent. The inherited bracket is the matrix
commutator.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (T Infinitesimal Tangent Joint)

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {P : Form K V}

/-- The compact rank-one direction is infinitesimally symplectic. -/
theorem symp_T (P : Form K V) (v : V) : Infinitesimal P (T P v) := by
  intro x y
  rw [Compact.T_apply,Compact.T_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    P.skew x v,P.skew y v,mul_neg,mul_neg,mul_comm]

/-- The infinitesimally symplectic condition is closed under commutators. -/
theorem symp_comm {X Y : End K V} (hX : Infinitesimal P X) (hY : Infinitesimal P Y) :
    Infinitesimal P (Compact.comm X Y) := by
  intro x y
  simp only [Compact.comm,LinearMap.sub_apply,mul_apply_eq_comp,map_sub]
  rw [hX x (Y y),hY x (X y),hX y (Y x),hY y (X x),P.skew (Y y) (X x),
    P.skew (X y) (Y x),neg_sub_neg]

variable [CharZero K] {G A : Type} [Group G] [Ring A] [Algebra K A]
    {σ : G →* A} {ρ : G →* End K V}

/-- The symplectic inverse image inside the joint Lie algebra. -/
def jointLie (P : Form K V) (σ : G →* A) (ρ : G →* End K V) :
    Submodule K (A × End K V) where
  carrier := {z | Tangent K (σ.prod ρ) z ∧ Infinitesimal P z.2}
  zero_mem' := ⟨diff.origin,fun x y => by simp⟩
  add_mem' hz hw := by
    refine ⟨(tangents K (σ.prod ρ)).add_mem hz.1 hw.1,fun x y => ?_⟩
    simp only [Prod.snd_add,LinearMap.add_apply,map_add,hz.2 x y,hw.2 x y]
  smul_mem' a _ hz := by
    refine ⟨(tangents K (σ.prod ρ)).smul_mem a hz.1,fun x y => ?_⟩
    simp only [Prod.smul_snd,LinearMap.smul_apply,map_smul,hz.2 x y]

namespace jointLie

/-- The compact coordinate of a joint tangent. -/
def compact (P : Form K V) (σ : G →* A) (ρ : G →* End K V) :
    jointLie P σ ρ →ₗ[K] End K V :=
  (LinearMap.snd K A (End K V)).comp (jointLie P σ ρ).subtype

/-- The old coordinate of a joint tangent. -/
def old (P : Form K V) (σ : G →* A) (ρ : G →* End K V) : jointLie P σ ρ →ₗ[K] A :=
  (LinearMap.fst K A (End K V)).comp (jointLie P σ ρ).subtype

/-- The matrix commutator is well-defined in the simultaneous tangent. -/
def bracket (z w : jointLie P σ ρ) : jointLie P σ ρ :=
  ⟨z.val*w.val-w.val*z.val,diff.commutator z.property.1 w.property.1,
    symp_comm z.property.2 w.property.2⟩

/-- A tangent with vanishing old component is a tangent over the
old identity. This uses no assertion about actual group kernels. -/
theorem fibre {z : jointLie P σ ρ} (hz : old P σ ρ z = 0) :
    Tangent K (σ.prod ρ) (0,compact P σ ρ z) := by
  rw [← hz]
  exact z.property.1

end jointLie
end OddZeta.V3.Symplectic

#lint+ docBlameThm
