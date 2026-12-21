module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveSupply
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The canonical bracket tensor and its universal linear extension · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- Multiplicative-to-additive maps on the nonzero algebraic numbers extend
linearly after passing to logarithmic brackets. -/
def Universal (v : ℂ → V) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (f : AlgNumbers → W),
    (∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) →
    ∃ L : V →ₗ[ℂ] W, ∀ x : AlgNumbers, x ≠ 0 → L (v (x : ℂ)) = f x

/-- The canonical additive logarithmic space of algebraic numbers over ℂ. -/
abbrev Brackets := ℂ ⊗[ℤ] Additive AlgNumbersˣ

/-- Tensor of a unit with one, extended by zero outside the algebraic units. -/
def bracketTensor (x : ℂ) : Brackets :=
  if h : x ∈ AlgNumbers ∧ x ≠ 0 then
    (1 : ℂ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (⟨x,h.1⟩ : AlgNumbers)
      (fun he ↦ h.2 (congrArg Subtype.val he)))
  else 0

/-- Evaluation on the actual domain of logarithmic arguments. -/
theorem bracketTensor_apply (x : AlgNumbers) (hx : x ≠ 0) :
    bracketTensor x = (1 : ℂ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 x hx) := by
  have h : (x : ℂ) ∈ AlgNumbers ∧ (x : ℂ) ≠ 0 :=
    ⟨x.property,fun he ↦ hx (Subtype.ext he)⟩
  exact dite_eq_left h

/-- The tensor bracket is additive on multiplication. -/
theorem bracketTensor_bracket : IsBracket bracketTensor := by
  intro x y hx hy hx' hy'
  let a : AlgNumbers := ⟨x,hx⟩
  let b : AlgNumbers := ⟨y,hy⟩
  have ha : a ≠ 0 := fun he ↦ hx' (congrArg Subtype.val he)
  have hb : b ≠ 0 := fun he ↦ hy' (congrArg Subtype.val he)
  change bracketTensor ((a * b : AlgNumbers) : ℂ) = bracketTensor a + bracketTensor b
  rw [bracketTensor_apply _ (mul_ne_zero ha hb),bracketTensor_apply _ ha,
    bracketTensor_apply _ hb,← TensorProduct.tmul_add]
  congr 1
  apply Additive.toMul.injective
  exact Units.ext rfl

/-- The claimed linear-extension property holds in the canonical model. -/
theorem bracketTensor_universal : Universal bracketTensor := by
  intro W _ _ f hf
  let g : Additive AlgNumbersˣ →+ W :=
    { toFun := fun x ↦ f x.toMul.val
      map_zero' := by
        have h := hf 1 1 one_ne_zero one_ne_zero
        rw [one_mul] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      map_add' := fun x y ↦ hf x.toMul.val y.toMul.val x.toMul.ne_zero y.toMul.ne_zero }
  refine ⟨g.toIntLinearMap.liftBaseChange ℂ, fun x hx ↦ ?_⟩
  rw [bracketTensor_apply x hx, LinearMap.liftBaseChange_one_tmul]
  rfl

/-- A universal bracket space realizes every normalized finite valuation. -/
theorem Universal.finite (U : Universal v) : FiniteReadings v := by
  intro ℓ A
  apply U (fun x ↦ (A.v x : ℂ))
  intro x y hx hy
  have hx' : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hy' : (y : ℂ) ≠ 0 := fun h ↦ hy (Subtype.ext h)
  change (A.v ((x : ℂ) * y) : ℂ) = _
  rw [A.mul hx' hy',Complex.ofReal_add]

/-- The archimedean readings at all embeddings follow by the same extension. -/
theorem Universal.archimedean {P : Type} {D : Places V P} (U : Universal D.v) :
    Ordinary.Archimedean D := by
  intro σ
  apply U (fun x ↦ (Real.log ‖(σ x : ℂ)‖ : ℂ))
  intro x y hx hy
  have hx' : (σ x : ℂ) ≠ 0 := fun h ↦ (map_ne_zero σ).mpr hx (Subtype.ext h)
  have hy' : (σ y : ℂ) ≠ 0 := fun h ↦ (map_ne_zero σ).mpr hy (Subtype.ext h)
  rw [map_mul]
  change (Real.log ‖(σ x : ℂ) * σ y‖ : ℂ) = _
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx') (norm_ne_zero_iff.mpr hy'),Complex.ofReal_add]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
