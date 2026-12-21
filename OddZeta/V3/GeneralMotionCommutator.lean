module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionParity
public import OddZeta.V3.GeneralMotionTranslation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # One commutator kills all old coefficients · v3.0.0

The sign element and an arbitrary original group element produce
a translation with the old coefficient systems and compact linear
parts fixed. Its first component is minus twice the centered cocycle.
The sign element itself need not be a rational Galois element.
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

namespace Step

variable {u : Γ → Point A X Z}

omit [Group Γ] in
/-- Read a joint left substitution above the identity of all graded actions. -/
theorem pure (S : Step K A X Z) (h : Allowed K u (S.act B))
    (ha : S.a = 1) (hr : S.r = 1) (ht : S.t = 1) (hx : S.x = v) :
    Translation B u v S.z := by
  cases S
  simp only at ha hr ht hx
  subst_vars
  exact h

end Step

namespace Dynamics

variable (D : Dynamics ρ τ x z B) [CharZero K]

include D

omit [CharZero K] in
/-- A single commutator gives each centered displacement, up to
the scalar factor minus two and a central translation. -/
theorem commutator (hs : Allowed K (orbit σ x z) ((signStep s v B).act B))
    (central : ∀ g, s * σ g * s = σ g) (g : Γ) :
    ∃ w, Translation B (orbit σ x z) ((-2 : K) • centered ρ x v g) w := by
  let S := signStep s v B
  let G := actual σ ρ τ x z g
  let H := actual σ ρ τ x z g⁻¹
  have hi : S.Sim B := sign_sim _ _ _
  have hj : (S.after B G).Sim B := S.after_sim B G hi (D.actual_sim σ g)
  have hk : ((S.after B G).after B S).Sim B := Step.after_sim B _ _ hj hi
  have hg := S.after_allowed B G hi hs (D.allowed σ g)
  have hh := Step.after_allowed B _ S hj hg hs
  have ht := Step.after_allowed B _ H hk hh (D.allowed σ g⁻¹)
  refine ⟨_,Step.pure _ ht ?_ ?_ ?_ ?_⟩
  · change s*σ g*s*σ g⁻¹ = 1
    rw [central,← map_mul,mul_inv_cancel,map_one]
  · change (-1 : End K X)*ρ g*(-1)*ρ g⁻¹ = 1
    rw [neg_one_mul,mul_neg_one,neg_neg,← map_mul,mul_inv_cancel,map_one]
  · change (1 : K)*(τ g : K)*1*(τ g⁻¹ : K) = 1
    rw [one_mul,mul_one,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one]
  · simp only [Step.after,S,G,H,signStep,actual,neg_one_mul,mul_neg_one,neg_neg,
      LinearMap.neg_apply,one_apply_eq_self,map_add,D.inverse,centered,neg_smul,two_smul]
    abel

/-- Scalar interpolation removes the common factor in the commutator. -/
theorem displacement (hs : Allowed K (orbit σ x z) ((signStep s v B).act B))
    (central : ∀ g, s * σ g * s = σ g) (g : Γ) :
    ∃ w, Translation B (orbit σ x z) (centered ρ x v g) w := by
  obtain ⟨w,hw⟩ := D.commutator hs central g
  have he := hw.scale (-2 : K)⁻¹
  rw [inv_smul_smul₀ (by norm_num : (-2 : K) ≠ 0)] at he
  exact ⟨_,he⟩

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
