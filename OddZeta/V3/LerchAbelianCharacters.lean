module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianCyclo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive weight-one character classes and their actual logarithms · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Character.Kummer

variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- The regular even primitive characters in the benchmark. -/
abbrev WeightOne := {i : Character.Index // i.j = 1}

/-- The squared-modulus formula contributes the factor minus one half. -/
def weight (i : WeightOne) (a : (ZMod i.val.f)ˣ) : AlgNumbers :=
  Character.coefficient i.val.χ a * (-1 / 2)

/-- The explicit character direction in the logarithmic space. -/
def unit (v : ℂ → V) (i : WeightOne) : V :=
  ∑ a : (ZMod i.val.f)ˣ, weight i a • v (modulus a.val)

/-- A unit index in the character group never gives a vanishing modulus. -/
theorem modulus_pos (i : WeightOne) (a : (ZMod i.val.f)ˣ) :
    0 < Character.square a.val := by
  have : Nontrivial (ZMod i.val.f) :=
    ZMod.nontrivial_iff.mpr (i.val.level_ne_one i.property)
  exact Character.square_pos a.isUnit.ne_zero

/-- The actual algebraic number used in the weighted sum is nonzero. -/
theorem modulus_ne (i : WeightOne) (a : (ZMod i.val.f)ˣ) : modulus a.val ≠ 0 :=
  fun h ↦ Complex.ofReal_ne_zero.mpr (modulus_pos i a).ne' (congrArg Subtype.val h)

/-- The coefficients sum to zero because a regular character of weight
one has conductor greater than one. -/
theorem weight_sum (i : WeightOne) : ∑ a : (ZMod i.val.f)ˣ, weight i a = 0 := by
  have : Nontrivial (ZMod i.val.f) :=
    ZMod.nontrivial_iff.mpr (i.val.level_ne_one i.property)
  have ht := Character.gauss_frequency i.val.prim 0
  rw [MulChar.map_nonunit _ (not_isUnit_zero),zero_mul] at ht
  simp only [zero_mul,AddChar.map_zero_eq_one,mul_one] at ht
  apply (algebraMap AlgNumbers ℂ).injective
  rw [map_sum,map_zero]
  change (∑ a : (ZMod i.val.f)ˣ, (i.val.χ⁻¹ a / Character.gauss i.val.χ) *
    (algebraMap AlgNumbers ℂ (-1 / 2))) = 0
  rw [← sum_mul,← Finset.sum_div,ht,zero_div,zero_mul]

/-- Any linear logarithmic reading at the given embedding gives precisely
the character value times the analytic Dirichlet value. -/
theorem unit_read (i : WeightOne) (b : (ZMod i.val.f)ˣ)
    (L : V →ₗ[AlgNumbers] ℂ)
    (h : ∀ a : (ZMod i.val.f)ˣ, L (v (modulus a.val)) =
      (Real.log (Character.square (a.val * b.val)) : ℂ)) :
    L (unit v i) = i.val.χ b * i.val.value := by
  rw [unit,map_sum,← Character.logarithmic_transform i.val i.property b]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_smul,h,Algebra.smul_def,weight,map_mul,map_div₀,map_neg,map_one,map_ofNat]
  change ((Character.coefficient i.val.χ a : ℂ) * (-1 / 2)) * _ = _
  ring

/-- Evaluation of the marked logarithm at the identity embedding. -/
theorem unit_log (U : Universal v) (i : WeightOne) : logarithm U (unit v i) = i.val.value := by
  have he (a : (ZMod i.val.f)ˣ) : logarithm U (v (modulus a.val)) =
      (Real.log (Character.square (a.val * (1 : (ZMod i.val.f)ˣ).val)) : ℂ) := by
    rw [logarithm_apply U (modulus a.val).property
      (fun e ↦ modulus_ne i a (Subtype.ext e)), Units.val_one,mul_one]
    exact adjusted_real (modulus_pos i a).le
  rw [unit_read i 1 (logarithm U) he, Units.val_one,map_one,one_mul]

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
