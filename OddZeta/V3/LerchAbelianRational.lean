module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianDivisor
public import OddZeta.V3.LerchExteriorDescent
public import OddZeta.V3.CharacterLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrality of a rational linear combination of brackets · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open scoped Alternating

variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}
  {K : IntermediateField ℚ AlgNumbers}

/-- A multiplicative argument in a subfield, viewed in the algebraic closure. -/
def number (x : Additive Kˣ) : AlgNumbers := x.toMul.val.val

/-- These are nonzero arguments. -/
theorem number_ne (x : Additive Kˣ) : number x ≠ 0 :=
  fun h ↦ x.toMul.ne_zero (Subtype.ext h)

/-- The logarithmic map restricted to one intermediate field, before tensoring. -/
def raw (v : ℂ → V) (x : Additive Kˣ) : V := v (number x)

/-- The unextended map is a homomorphism over the integers. -/
def principal (h : IsBracket v) (K : IntermediateField ℚ AlgNumbers) : Additive Kˣ →ₗ[ℤ] V :=
  AddMonoidHom.toIntLinearMap
    { toFun := raw v
      map_zero' := h.one
      map_add' := fun x y ↦ h (number x).property (number y).property
        (fun e ↦ number_ne x (Subtype.ext e)) (fun e ↦ number_ne y (Subtype.ext e)) }

/-- The algebraic span of the multiplicative group at a fixed level. -/
def levelSpace (v : ℂ → V) (K : IntermediateField ℚ AlgNumbers) : Submodule AlgNumbers V :=
  Submodule.span AlgNumbers (Set.range (raw v (K := K)))

/-- The algebraic span of the global units at a fixed level. -/
def unitSpace (v : ℂ → V) (K : IntermediateField ℚ AlgNumbers) : Submodule AlgNumbers V :=
  Submodule.span AlgNumbers {y | ∃ x : Additive Kˣ,
    IsIntegral ℤ (number x) ∧ IsIntegral ℤ (number x)⁻¹ ∧ raw v x = y}

/-- Clearing a rational divisor relation gives an actual global unit.
The denominator lemma is applied to the image of the multiplicative group. -/
theorem rational_unit (h : IsBracket v) (U : Universal v) {z : V}
    (hz : z ∈ Submodule.span ℚ (Set.range (raw v (K := K))))
    (hd : ∀ r, valuation U r z = 0) : z ∈ unitSpace v K := by
  obtain ⟨n,hn,hm⟩ := Character.Cube.Suspension.Lattice.denominator
    (LinearMap.range (principal h K)) hz
  obtain ⟨x,hx⟩ := hm
  change v (number x) = n • z at hx
  have hu : ∀ r : Place, r.ord (number x) = 0 := by
    intro r
    apply Rat.cast_injective (α := ℂ)
    rw [← valuation_apply U r (number_ne x),hx,map_zsmul,hd,smul_zero,Rat.cast_zero]
  obtain ⟨hi,hj⟩ := (units_iff (number_ne x)).mp hu
  apply ((unitSpace v K).smul_mem_iff (Int.cast_ne_zero.mpr hn : (n : AlgNumbers) ≠ 0)).mp
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.subset_span ⟨x,hi,hj,hx⟩

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
