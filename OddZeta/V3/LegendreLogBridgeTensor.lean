module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianActual
public import OddZeta.V3.LerchPhaseRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

The algebraic coefficient tensor embeds in the existing Lerch
bracket tensor. Its image is precisely the algebraic span of the
pure brackets, so complex scalar extension loses no formal relation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

/-- Multiplicative algebraic arguments in additive notation. -/
abbrev Arguments := Additive AlgNumbersˣ

/-- The formal logarithmic space over the algebraic numbers, with the
scalar factor written first as in the Lerch tensor. -/
abbrev V := AlgNumbers ⊗[ℤ] Arguments

/-- Integer-linear extension of the scalar inclusion. -/
def includeTensor : V →ₗ[ℤ] Brackets :=
  TensorProduct.map ((Algebra.linearMap AlgNumbers ℂ).restrictScalars ℤ) LinearMap.id

/-- Evaluation on elementary tensors. -/
theorem include_pure (a : AlgNumbers) (u : Arguments) :
    includeTensor (a ⊗ₜ[ℤ] u) = (a:ℂ) ⊗ₜ[ℤ] u := rfl

/-- The canonical change of scalars to the Lerch model. -/
def embed : V →ₗ[AlgNumbers] Brackets where
  toFun := includeTensor
  map_add' := map_add includeTensor
  map_smul' a x := by
    rw [RingHom.id_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,map_add,smul_add,hx,hy]
    | tmul b u =>
      rw [TensorProduct.smul_tmul',smul_eq_mul,include_pure,include_pure]
      change ((a:ℂ) * (b:ℂ)) ⊗ₜ[ℤ] u = (a:ℂ) • ((b:ℂ) ⊗ₜ[ℤ] u)
      rw [TensorProduct.smul_tmul',smul_eq_mul]

/-- A pure tensor is carried to the same pure tensor with complex scalar. -/
theorem embed_pure (a : AlgNumbers) (u : Arguments) :
    embed (a ⊗ₜ[ℤ] u) = (a:ℂ) ⊗ₜ[ℤ] u := rfl

/-- A linear retraction of the scalar inclusion provides an explicit
left inverse on the underlying integer tensors. -/
theorem embed_injective : Function.Injective embed := by
  let i := Algebra.linearMap AlgNumbers ℂ
  have hi : Function.Injective i := (algebraMap AlgNumbers ℂ).injective
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f : Brackets →ₗ[ℤ] V := TensorProduct.map (r.restrictScalars ℤ) LinearMap.id
  apply Function.LeftInverse.injective (g := f)
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul a u =>
    have ha : r (a:ℂ) = a := DFunLike.congr_fun hr a
    rw [embed_pure]
    change r (a:ℂ) ⊗ₜ[ℤ] u = _
    rw [ha]

/-- Pure formal bracket, zero outside the algebraic multiplicative group. -/
def bracket (x : ℂ) : V :=
  if h : x ∈ AlgNumbers ∧ x ≠ 0 then
    (1:AlgNumbers) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (⟨x,h.1⟩ : AlgNumbers)
      (fun he => h.2 (congrArg Subtype.val he)))
  else 0

/-- Compatibility includes the zero extension. -/
theorem embed_bracket (x : ℂ) : embed (bracket x) = bracketTensor x := by
  rw [bracket,bracketTensor]
  split
  · rw [embed_pure]
    rfl
  exact map_zero _

/-- The image is the algebraic subspace of the canonical Lerch tensor. -/
theorem embed_range :
    LinearMap.range embed = Submodule.span AlgNumbers (Set.range bracketTensor) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a u =>
      have he : embed (a ⊗ₜ[ℤ] u) = a • bracketTensor u.toMul.val := by
        rw [embed_pure,bracketTensor_apply _ u.toMul.ne_zero,
          show Units.mk0 u.toMul.val u.toMul.ne_zero = u.toMul from Units.ext rfl]
        change (a:ℂ) ⊗ₜ[ℤ] u = (a:ℂ) • ((1:ℂ) ⊗ₜ[ℤ] u)
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  rintro _ ⟨x,rfl⟩
  exact ⟨bracket x,embed_bracket x⟩

/-- The same additive logarithm as in the primitive Lerch comparison. -/
def reading : V →ₗ[AlgNumbers] ℂ := Abelian.canonical.log.comp embed

/-- The only discrepancy in a principal logarithm is a rational Tate term. -/
theorem read_bracket {x : ℂ} (ha : x ∈ AlgNumbers) (hn : x ≠ 0) :
    reading (bracket x) = Complex.log x - (Abelian.turns x:ℂ) * tau := by
  rw [reading,LinearMap.comp_apply,embed_bracket]
  exact Abelian.logarithm_apply bracketTensor_universal ha hn

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
