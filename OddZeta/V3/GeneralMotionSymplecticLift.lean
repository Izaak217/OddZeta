module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticAllDirections
public import OddZeta.V3.GeneralMotionSymplecticJointLie
public import OddZeta.V3.FrobeniusJetTangent

/-! # Joint rank-one lifts from a compact open projection · v3.0.0

The old component is arbitrary and finite-dimensional. A power of
each lattice slide lifts to the original group. Its velocity and the
linearity of the tangent space then give all compact directions.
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

open Compact (Tangent Infinitesimal Joint)

variable [CharZero K] {A : Type} [Ring A] [Algebra K A]
    [FiniteDimensional K A] [IsAlgClosed K] (σ : H →* A)

omit [Algebra ℚ_[2] K] in
/-- A transvection with nonzero parameter yields the rank-one
direction in the image of the simultaneous tangent. -/
theorem slide_lifts {x : V} {a : K} (ha : a ≠ 0) {s : H} (hs : ρ s = slide P x a) :
    T P x ∈ LinearMap.range (jointLie.compact P σ ρ) := by
  have hn : (a • T P x) * (a • T P x) = 0 := by
    have he : T P x * T P x = 0 := by
      ext y
      rw [mul_apply_eq_comp,Compact.T_apply,Compact.T_apply,map_smul,
        Compact.alt,smul_zero,zero_smul,LinearMap.zero_apply]
    rw [smul_mul_assoc,mul_smul_comm,he,smul_zero,smul_zero]
  have hi : Infinitesimal P (a • T P x) := by
    intro y z
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,symp_T P x y z]
  obtain ⟨b,hb⟩ := GeneralMotion.Frobenius.joint_tangent (K := K) σ ρ s hs hn
  apply ((LinearMap.range (jointLie.compact P σ ρ)).smul_mem_iff ha).mp
  exact ⟨⟨(b,a • T P x),hb,hi⟩,rfl⟩

namespace DyadicMark

variable [FiniteDimensional K V] (M : DyadicMark B₀ Λ Φ P ρ)

include M in
/-- Every compact rank-one direction lifts into the joint tangent
after any finite restriction, even with an arbitrary old representation. -/
theorem onto (B : Polarized B₀ Λ) (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0)
    (hH : H.index ≠ 0) (v : V) : ∃ z, jointLie.compact P σ ρ z = T P v := by
  change T P v ∈ LinearMap.range (jointLie.compact P σ ρ)
  refine M.all_directions B _ ?_ v
  intro x hx
  obtain ⟨s,a,ha,hs⟩ := M.slides B index hH hx
  exact slide_lifts σ ha hs

/-- The joint Lie datum for compact separation is derived from the
finite-index arithmetic projection and the comparison marking. -/
def joint (M : DyadicMark B₀ Λ Φ P ρ) (B : Polarized B₀ Λ) (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0)
    (hH : H.index ≠ 0) : Joint P (jointLie P σ ρ) where
  bracket := jointLie.bracket
  pr := jointLie.compact P σ ρ
  preserves := fun _ _ => rfl
  symp := fun z => z.property.2
  onto := M.onto σ B index hH

end DyadicMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
