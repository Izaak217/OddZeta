module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianCharacters
public import OddZeta.V3.LerchAbelianSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive logarithmic columns are classes of global units · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Character.Kummer

variable {m N : ℕ} [NeZero m] [NeZero N] {V : Type} [AddCommGroup V]
    [Module ℂ V] {v : ℂ → V}

/-- Every phase is integral at every finite place. -/
theorem phase_integral (r : Place) (a : ZMod m) : Character.Kummer.phase a ∈ r.A := by
  rw [← r.A.valuation_le_one_iff,← pow_le_one_iff_of_nonneg zero_le (NeZero.ne m),
    ← map_pow,phase_order,map_one]

/-- A geometric sum compares the complementary factors at any two primitive
phases of the same order. -/
theorem factor_le (r : Place) (a b : (ZMod m)ˣ) :
    r.A.valuation (1 - Character.Kummer.phase a.val) ≤
      r.A.valuation (1 - Character.Kummer.phase b.val) := by
  let n := (b⁻¹*a).val.val
  have he : Character.Kummer.phase b.val ^ n = Character.Kummer.phase a.val := by
    rw [phase_pow,show (n : ZMod m) = (b⁻¹*a).val from ZMod.natCast_zmod_val _,
      ← Units.val_mul, mul_inv_cancel_left]
  apply (r.A.valuation_le_iff _ _).mpr
  refine ⟨⟨∑ i ∈ range n, Character.Kummer.phase b.val ^ i,
    sum_mem (fun _ _ ↦ pow_mem (phase_integral r b.val) _)⟩,?_⟩
  exact (geom_sum_mul_neg _ n).trans (congrArg (1 - ·) he)

/-- The squared-modulus factorization in the common field. -/
theorem modulus_mul (a : ZMod m) :
    modulus a = (1 - Character.Kummer.phase a) * (1 - Character.Kummer.phase (-a)) := by
  have he : Character.Kummer.phase a * Character.Kummer.phase (-a) = 1 := by
    apply Subtype.ext
    change ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  rw [modulus_eq,mul_sub,mul_one,sub_mul,one_mul,he]
  ring

/-- The order of the squared modulus is constant on each unit orbit. -/
theorem modulus_order (r : Place) (i : WeightOne) (a b : (ZMod i.val.f)ˣ) :
    r.ord (modulus a.val) = r.ord (modulus b.val) := by
  have he : r.A.valuation (modulus a.val) = r.A.valuation (modulus b.val) := by
    rw [modulus_mul,modulus_mul,map_mul,map_mul,
      le_antisymm (factor_le r a b) (factor_le r b a),
      ← Units.val_neg,← Units.val_neg,le_antisymm (factor_le r (-a) (-b)) (factor_le r (-b) (-a))]
  obtain ⟨n,c,hn,hc,hq⟩ := r.spec (modulus_ne i b)
  rw [hq]
  exact r.ord_eq (modulus_ne i a) hn (by rw [he,hc])

/-- Regularity removes the whole divisor, including ramified primes. -/
theorem unit_vanish (U : Universal v) (i : WeightOne) (r : Place) :
    valuation U r (unit v i) = 0 := by
  let L := (valuation U r).restrictScalars AlgNumbers
  change L (∑ a, weight i a • v (modulus a.val)) = 0
  rw [map_sum]
  simp_rw [map_smul]
  have he (a : (ZMod i.val.f)ˣ) :
      L (v (modulus a.val)) = (r.ord (modulus (1 : ZMod i.val.f)) : ℂ) :=
    (valuation_apply U r (modulus_ne i a)).trans (congrArg Rat.cast (modulus_order r i a 1))
  simp_rw [he]
  rw [← sum_smul,weight_sum,zero_smul]

/-- These explicit primitive directions lie in the actual number-field
unit span at each common multiple of the conductors. -/
theorem unit_mem (h : IsBracket v) (U : Universal v) (i : WeightOne) (hi : i.val.f ∣ N) :
    unit v i ∈ unitSpace v (cyclo N) := by
  refine kernel_unit h U ?_ (unit_vanish U i)
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (in_level v (modulus_mem hi a.val) (modulus_ne i a))

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
