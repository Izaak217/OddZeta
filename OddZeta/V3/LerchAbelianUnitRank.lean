module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianCyclo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The upper rank bound from the actual group of global units · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open NumberField

variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}
    (K : IntermediateField ℚ AlgNumbers) [NumberField K]

/-- The inclusion of the global units into the multiplicative group of K. -/
def includeUnit : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

omit [NumberField K] in
/-- Both integrality conditions exactly give a unit of the ring of integers. -/
theorem realize_unit (x : Additive Kˣ) (hi : IsIntegral ℤ (number x))
    (hj : IsIntegral ℤ (number x)⁻¹) :
    ∃ u : (𝓞 K)ˣ, includeUnit K u = x.toMul := by
  have he : IsIntegral ℤ x.toMul.val :=
    (isIntegral_algebraMap_iff (B := AlgNumbers)).mp hi
  have hf : IsIntegral ℤ (x.toMul.val)⁻¹ := by
    apply (isIntegral_algebraMap_iff (B := AlgNumbers)).mp
    rw [map_inv₀]
    exact hj
  let u : (𝓞 K)ˣ := ⟨⟨_,he⟩,⟨_,hf⟩,by
    apply Subtype.ext
    exact mul_inv_cancel₀ x.toMul.ne_zero,by
    apply Subtype.ext
    exact inv_mul_cancel₀ x.toMul.ne_zero⟩
  exact ⟨u,Units.ext rfl⟩

/-- The logarithmic map on global units as an additive homomorphism. -/
def onUnits (h : IsBracket v) : Additive (𝓞 K)ˣ →+ V where
  toFun x := principal h K (Additive.ofMul (includeUnit K x.toMul))
  map_zero' := by rw [toMul_zero,map_one,ofMul_one,map_zero]
  map_add' x y := by rw [toMul_add,map_mul,ofMul_mul,map_add]

omit [NumberField K] in
/-- Roots of unity disappear in the complex vector space. -/
theorem torsion_zero (h : IsBracket v) (x : NumberField.Units.torsion K) :
    onUnits K h (Additive.ofMul x.val) = 0 := by
  have ht := (CommGroup.mem_torsion x.val).mp x.property
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have hz : (n : ℂ) • onUnits K h (Additive.ofMul x.val) = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,← ofMul_pow,he,
      ofMul_one,map_zero]
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Brackets of a fundamental system of units. -/
def fundamental (h : IsBracket v) (i : Fin (NumberField.Units.rank K)) : V :=
  onUnits K h (Additive.ofMul (NumberField.Units.fundSystem K i))

/-- Every unit class is in the algebraic span of this fixed finite family. -/
theorem unit_bound (h : IsBracket v) :
    unitSpace v K ≤ Submodule.span AlgNumbers (Set.range (fundamental K h)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hi,hj,rfl⟩
  obtain ⟨u,hu⟩ := realize_unit K x hi hj
  have he : raw v x = onUnits K h (Additive.ofMul u) := by
    change _ = principal h K (Additive.ofMul (includeUnit K u))
    rw [hu]
    rfl
  obtain ⟨⟨ζ,e⟩,hζ,-⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  rw [he,hζ,ofMul_mul,map_add,torsion_zero,zero_add,ofMul_prod,map_sum]
  exact Submodule.sum_mem _ (fun i _ ↦ by
    rw [ofMul_zpow,map_zsmul,← Int.cast_smul_eq_zsmul AlgNumbers]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
