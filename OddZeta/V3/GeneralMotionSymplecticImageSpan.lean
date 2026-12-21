module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticJointLie
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Linear identities on arithmetic tangents · v3.0.0

A projection need only be compatible with the actual arithmetic
matrices. The tangent belongs to their linear span, so all linear
and bilinear compatibilities extend from those matrices.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

open Polynomial

/-- The linear span of the actual representation. -/
def imageSpan (K : Type) [Field K] [Algebra K A] (σ : G →* A) : Submodule K A :=
  Submodule.span K (Set.range σ)

/-- Induction on the span using only arithmetic representatives. -/
theorem imageSpan_induction {p : A → Prop}
    (rep : ∀ g, p (σ g)) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a+b)) (smul : ∀ (c : K) a, p a → p (c • a))
    {x : A} (hx : x ∈ imageSpan K σ) : p x := by
  unfold imageSpan at hx
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨g,rfl⟩ := h; exact rep g
  | zero => exact zero
  | add a b _ _ ih ik => exact add a b ih ik
  | smul c a _ ih => exact smul c a ih

/-- Every tangent lies in the linear span of the group. -/
theorem tangent_mem {v : A} (h : Tangent K σ v) : v ∈ imageSpan K σ := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  have hh (g : G) : l (σ g) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hl _ (Submodule.subset_span ⟨g,rfl⟩)
  have he := h _ (.linear l) hh (C (l 1) + X*C (l v)) (fun t => by
    simp only [eval_add,eval_C,eval_mul,eval_X,map_add,map_smul,smul_eq_mul])
  simpa only [coeff_add,coeff_C_succ,coeff_mul_C,coeff_X_one,one_mul,zero_add] using he

/-- A linear readout that preserves the identity and represents the
new group action carries the tangent into its tangent. -/
theorem tangent_map {B : Type} [Ring B] [Algebra K B] {v : A} (h : Tangent K σ v)
    {r : G →* B} (L : A →ₗ[K] B) (hl : ∀ g, L (σ g) = r g) :
    Tangent K r (L v) := by
  intro f hf hz p hp
  have he : L 1 = 1 := by simpa only [map_one] using hl 1
  apply h _ ((PolynomialMap.linear L).pull hf) _ p
  · intro t
    simp only [hp,map_add,map_smul,he]
  · intro g
    simp only [hl,hz]

namespace jointLie

variable [CharZero K] {V : Type} [AddCommGroup V] [Module K V]
    {P : Form K V} {ρ : G →* End K V}

/-- The old component is tangent to the original old representation. -/
theorem old_tangent (z : jointLie P σ ρ) : Tangent K σ (old P σ ρ z) :=
  tangent_map z.property.1 (LinearMap.fst K A (End K V)) (fun _ => rfl)

/-- The old component lies in the linear span of the arithmetic image. -/
theorem old_mem (z : jointLie P σ ρ) : old P σ ρ z ∈ imageSpan K σ :=
  tangent_mem (old_tangent z)

/-- The old projection preserves commutators. -/
theorem old_bracket (z w : jointLie P σ ρ) :
    old P σ ρ (bracket z w) =
    old P σ ρ z * old P σ ρ w - old P σ ρ w * old P σ ρ z := rfl

end jointLie
end OddZeta.V3.Symplectic

#lint+ docBlameThm
