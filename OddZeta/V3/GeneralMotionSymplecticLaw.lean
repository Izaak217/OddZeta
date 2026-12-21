module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticGeometry
public import OddZeta.V3.GeneralMotionDynamics
import Mathlib.Tactic.Abel

/-! # Symplectic product law with its actual affine coordinates · v3.0.0

The arithmetic multiplication of the original relative paths is
computed before taking any polynomial specializations. The inverse
of the temporary change of coordinates is a linear isomorphism.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

namespace Geometry

variable {P : Form K V} (G : Geometry P ρ τ p)

/-- Central law on all arithmetic translates. -/
theorem second (g h : Γ) :
    G.normalized (g*h) = G.normalized g + (τ g : K) • G.normalized h +
      cross P (p g) (repeatAction J ρ g (p h)) := by
  funext b
  rcases b with ⟨⟨j,k⟩,hjk⟩
  let t : Punct j := ⟨k,hjk⟩
  let w := (G.row j h (1,0,0)).2.2
  have hs := G.closed_shift g j t (p h j) w
  have hm : G.row j (g*h) (1,0,0) = G.row j g (1,0,0) + G.row j g (0,p h j,w) := by
    rw [map_mul,mul_apply_eq_comp,G.marked h,← map_add]
    congr 1
    ext <;> simp [w]
  change (G.pair j t).read (p (g*h) j) (G.row j (g*h) (1,0,0)).2.2 =
    (G.pair j t).read (p g j) (G.row j g (1,0,0)).2.2 +
    (τ g : K) * (G.pair j t).read (p h j) w + P.ψ (p g t.val) (ρ g (p h j))
  rw [add_assoc,← hs,hm,G.C.crossed g h j,Prod.snd_add,Prod.snd_add]
  simp only [Pairing.read,Pi.add_apply,map_add,mul_add]
  abel

/-- The action satisfies all the bilinear laws for general old-system density. -/
theorem dynamics :
    GeneralMotion.Dynamics (repeatAction J ρ) τ p G.normalized (cross P) where
  sim g v u := by
    funext b
    exact G.absolute g b.val.1 ⟨b.val.2,b.property⟩ (v b.val.2) (u b.val.1)
  first g h := funext (G.C.crossed g h)
  second := G.second

/-- The nonzero residue normalization at a selected pole. -/
def scale (b : Pole J) := (G.pair b.val.1 ⟨b.val.2,b.property⟩).normalizer

/-- Non-vanishing of that scalar follows from relative duality. -/
theorem scale_ne (b : Pole J) : G.scale b ≠ 0 :=
  (G.pair b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne

/-- Correction from the choice of a compact lift. -/
def tilt (b : Pole J) := (G.pair b.val.1 ⟨b.val.2,b.property⟩).tilt

/-- Undo the change of coordinates without losing any relative columns. -/
def restore : ((J → V) × (Pole J → K)) ≃ₗ[K] ((J → V) × (Pole J → K)) where
  toFun y := (y.1,fun b => (G.scale b)⁻¹ * (y.2 b - G.tilt b (y.1 b.val.1)))
  invFun y := (y.1,fun b => G.scale b * y.2 b + G.tilt b (y.1 b.val.1))
  left_inv y := by
    refine Prod.ext rfl ?_
    funext b
    exact (congrArg (fun t => t + G.tilt b (y.1 b.val.1))
      (mul_inv_cancel_left₀ (G.scale_ne b) _)).trans (sub_add_cancel _ _)
  right_inv y := by
    refine Prod.ext rfl ?_
    funext b
    simp only [add_sub_cancel_right,inv_mul_cancel_left₀ (G.scale_ne b)]
  map_add' u v := by
    refine Prod.ext rfl ?_
    funext b
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm,mul_add]
  map_smul' a u := by
    refine Prod.ext rfl ?_
    funext b
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,
      map_smul,← smul_sub,mul_smul_comm]

/-- The restored coordinates are precisely the given ones on the arithmetic orbit. -/
theorem restore_normalized (g : Γ) : G.restore (p g,G.normalized g) = (p g,G.raw g) := by
  refine Prod.ext rfl ?_
  funext b
  change (G.scale b)⁻¹ * (G.scale b * G.raw g b +
    G.tilt b (p g b.val.1) - G.tilt b (p g b.val.1)) = G.raw g b
  rw [add_sub_cancel_right,inv_mul_cancel_left₀ (G.scale_ne b)]

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
