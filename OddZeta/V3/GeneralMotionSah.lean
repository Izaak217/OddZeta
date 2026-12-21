module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionWords
public import OddZeta.V3.GeneralMotionMarking
import Mathlib.Tactic.Abel

/-! # Sah's scalar argument on a repeated compact system · v3.0.0

A central scalar in the new compact image determines a unique
rational center. Each commutator against it has trivial compact
and Tate parts. Faltings projection and the Kummer injection then
give full span over the chosen coefficient field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

variable {σ : Γ →* A} {ρ : Γ →* End K V} {R : Γ →* End K X}
    {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z} {B : X →ₗ[K] X →ₗ[K] Z}

/-- The scalar action is unchanged on the space of copies. -/
theorem Copies.scalar (C : Copies ρ R) {s : Γ} {d : K}
    (hs : ρ s = d • (1 : End K V)) : R s = d • (1 : End K X) := by
  rw [← C.action,hs,map_smul,C.unit]

/-- A scalar has no nonzero fixed vector unless it is the identity scalar. -/
theorem scalar_fixed {d : K} (hd : d ≠ 1) {u : X} (hu : d • u = u) : u = 0 := by
  have h : (d-1) • u = 0 := by rw [sub_smul,hu,one_smul,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd)

namespace Marking

variable {I L : Type} [Fintype I] [Fintype L] [Algebra ℚ_[2] K]
    {P : Arithmetic Γ L I} (M : Marking P R x)

include M in
/-- Existence of the rational center for the given scalar element. -/
theorem scalar_center {s : Γ} {d : K} (hd : d ≠ 1) (hs : R s = d • (1 : End K X)) :
    ∃ v : L → ℚ_[2], centered P.ρ P.x v s = 0 := by
  have he : extend M.e 0 = 0 := by simp [extend]; rfl
  have hin : Function.Injective (1-P.ρ s : End ℚ_[2] (L → ℚ_[2])) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    have hz : v-P.ρ s v = 0 := hv
    change v = 0
    apply injective M.e
    rw [he]
    apply scalar_fixed hd
    have ha := M.compact s v
    rw [hs,LinearMap.smul_apply,one_apply_eq_self,← sub_eq_zero.mp hz] at ha
    exact ha
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hin (P.x s)
  change v-P.ρ s v = P.x s at hv
  exact ⟨v,by rw [centered,← hv,sub_add_cancel,sub_self]⟩

end Marking

namespace Dynamics

variable (D : Dynamics R τ x z B)
include D

/-- Sah's commutator formula after moving the chosen affine origin. -/
theorem sah {s : Γ} {d : K} (hs : R s = d • (1 : End K X))
    {v : X} (hv : centered R x v s = 0) (g : Γ) :
    x (word s g) = (d-1) • centered R x v g := by
  have h : R s * R g = R g * R s := by simp [hs]
  have he : x s = v - R s v := eq_sub_of_add_eq (sub_eq_zero.mp hv)
  rw [D.first_word s g h,he,hs,centered]
  simp only [LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,sub_smul,one_smul,
    smul_add,smul_sub]
  abel

/-- The compact and Tate kernel alone supplies a spanning family of
first displacements. No condition is imposed on the old representation. -/
theorem kernel_span {I L : Type} [Fintype I] [Fintype L] [Algebra ℚ_[2] K]
    {P : Arithmetic Γ L I} (M : Marking P R x) (hi : LinearIndependent ℤ P.points)
    (C : Copies ρ R) {s : Γ} {d : K} (hd : d ≠ 1) (hs : ρ s = d • (1 : End K V)) :
    KernelSpan ρ τ x := by
  obtain ⟨v,hv⟩ := M.scalar_center hd (C.scalar hs)
  have hu : centered R x (extend M.e v-M.origin) s = 0 := by
    rw [M.transport,hv]
    simp [extend]
    rfl
  let W := Submodule.span K (Set.range (fun g : pureKernel ρ τ => x g.val))
  apply top_unique
  rw [← M.span hi v]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have hw : word s g ∈ pureKernel ρ τ := ⟨word_one ρ s g (by simp [hs]),word_tate τ s g⟩
  have he : x (word s g) ∈ W := Submodule.subset_span ⟨⟨_,hw⟩,rfl⟩
  have hl := W.smul_mem (d-1)⁻¹ he
  rw [D.sah (C.scalar hs) hu,inv_smul_smul₀ (sub_ne_zero.mpr hd)] at hl
  exact hl

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
