module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorPure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weight-two upper bound from the cyclotomic comparisons · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


open Character.Distribution

variable {I V P : Type} [AddCommGroup V] [Module ℂ V]
    {D : Places V P} {x : I → ℂ}

/-- Rational pushouts of the endpoint cubes and symmetric-square pullbacks.
Exactness identifies the kernel of projection modulo the unit with the
pure marked extension space. Only its rank bound and root comparisons are
required here. -/
structure Mixed (D : Places V P) (x : I → ℂ) where
  /-- The rational space of marked extensions of the second Tate line by
  the combined first Kummer extension. -/
  E : Type
  /-- Addition of extensions. -/
  [add : AddCommGroup E]
  /-- Rational multiples. -/
  [rat : Module ℚ E]
  /-- Projection modulo the bottom unit. -/
  image : E →ₗ[ℚ] (V ⊗[ℚ] V)
  /-- The upper-corner period in the chosen marking. -/
  period : E →ₗ[ℚ] ℂ
  /-- Pushout of the ordinary polylogarithm object at each argument. -/
  cube : I → E
  /-- Pullback of the symmetric square on the corresponding two classes. -/
  symmetric : I → E
  /-- The pushed-out Kummer tensor. -/
  cube_image : ∀ i, image (cube i) = D.left (x i) ⊗ₜ[ℚ] D.v (x i)
  /-- The product sends the unordered pair to the sum of its two orders. -/
  symmetric_image : ∀ i, image (symmetric i) =
    D.left (x i) ⊗ₜ[ℚ] D.v (x i) + D.v (x i) ⊗ₜ[ℚ] D.left (x i)
  /-- Changing the first logarithm by a Tate multiple changes the upper corner. -/
  cube_period : ∀ i, period (cube i) + (li (x i) 1 - D.log (D.left (x i))) *
    D.log (D.v (x i)) = li (x i) 2
  /-- The symmetric-square entry is the product of the two marked logarithms. -/
  symmetric_period : ∀ i, period (symmetric i) = D.log (D.left (x i)) * D.log (D.v (x i))
  /-- Marked pure classes in the kernel, at one common cyclotomic level. -/
  old : Pure (period.comp (LinearMap.ker image).subtype)

attribute [instance] Mixed.add Mixed.rat

namespace Mixed

variable (S : Mixed D x)

/-- The identity embedding gives an explicit rational offset for each
unprojected circular entry. -/
theorem root_period (a : Half S.old.m) :
    ∃ q : ℚ, S.period (S.old.root a).val =
      q • tau ^ 2 + (circularRow (rep a)).sum (fun i c ↦ c • i.val.value) := by
  obtain ⟨q,hq⟩ := S.old.circular a 1
  rw [S.old.identity,LinearMap.comp_apply,Submodule.subtype_apply,
    Units.val_one,mul_one,circular_value] at hq
  refine ⟨Character.tateCorrection 2 (rep a).val + q,?_⟩
  rw [hq,add_smul,add_right_comm]

/-- The old generators cover the entire rational kernel, by the Borel
rank bound and the explicit independence of the regulator rows. -/
theorem cover : LinearMap.ker S.image ≤ Submodule.span ℚ
    ({S.old.shear.val} ∪ Set.range (fun a ↦ (S.old.root a).val)) := by
  intro y hy
  let z : LinearMap.ker S.image := ⟨y,hy⟩
  let T := Submodule.span ℚ ({S.old.shear.val} ∪ Set.range (fun a ↦ (S.old.root a).val))
  have hm : Submodule.span ℚ (Set.range S.old.vectors) ≤
      T.comap (LinearMap.ker S.image).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(_|a),rfl⟩
    · exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton S.old.shear.val))
    · exact Submodule.subset_span (Set.mem_union_right _ ⟨a,rfl⟩)
  rw [S.old.spans] at hm
  exact hm (Submodule.mem_top (x := z))

/-- No assumed Fourier coordinates or spanning set is left in the mixed data. -/
def marking : Marking D x where
  E := S.E
  image := S.image
  period := S.period
  cube := S.cube
  symmetric := S.symmetric
  cube_image := S.cube_image
  symmetric_image := S.symmetric_image
  cube_period := S.cube_period
  symmetric_period := S.symmetric_period
  shear := S.old.shear.val
  shear_period := by
    have ht := S.old.shift 1
    rw [S.old.identity] at ht
    exact ht
  H := Half S.old.m
  old a := (S.old.root a).val
  cover := S.cover
  coeff a := circularRow (rep a)
  offset a := (S.root_period a).choose
  old_period a := (S.root_period a).choose_spec

end Mixed

/-- The geometric data can depend on the full finite list. -/
def CyclotomicComparisons (D : Places V P) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℂ), (∀ i, EndpointArgument (x i)) →
    Nonempty (Mixed D x)

/-- The needed pure presentation is a consequence of the rational geometric
comparisons, the Borel bound and the classical root formulas. -/
theorem CyclotomicComparisons.presentations (h : CyclotomicComparisons D) :
    Presentations D := by
  intro I _ x hx
  obtain ⟨S⟩ := h x hx
  exact ⟨S.marking⟩

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
