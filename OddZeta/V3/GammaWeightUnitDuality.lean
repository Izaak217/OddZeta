module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitCriterion
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Odd tests on a cyclic subgroup of the residue units · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


open DirichletCharacter

variable {N m p : ℕ} [NeZero N]

/-- A power of the class of p is minus one exactly when no odd character
of this level is trivial on the class of p. -/
theorem odd_test (hc : p.Coprime m) :
    (∃ k : ℕ, (p : ZMod m)^k = -1) ↔
      ∀ χ : DirichletCharacter ℂ m, χ (-1) = -1 → χ (p : ZMod m) ≠ 1 := by
  refine ⟨fun ⟨k,hk⟩ χ ho he ↦ ?_,fun h ↦ ?_⟩
  · have hh := congrArg χ hk
    rw [map_pow,he,one_pow,ho] at hh
    norm_num at hh
  · let u := ZMod.unitOfCoprime p hc
    have hp : (-1 : (ZMod m)ˣ) ∈ Subgroup.zpowers u := by
      apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ _ _).mp
      intro φ hφ
      let χ : DirichletCharacter ℂ m := MulChar.ofUnitHom φ
      have hχ : χ (p : ZMod m) = 1 := by
        rw [← ZMod.coe_unitOfCoprime _ hc]
        change MulChar.ofUnitHom φ u.val = 1
        rw [MulChar.ofUnitHom_coe,hφ u (Subgroup.mem_zpowers u),Units.val_one]
      have hs := opposite (χ := χ) (w := 2)
        (fun ht ↦ h χ (by simpa using ht) hχ)
      have hv : χ (-1) = 1 := by simpa using hs
      change MulChar.ofUnitHom φ (-1) = 1 at hv
      rw [← Units.val_inj,Units.val_one,← MulChar.ofUnitHom_coe,Units.val_neg,Units.val_one]
      exact hv
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      ((isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.mpr hp)
    refine ⟨k,?_⟩
    have he := congrArg Units.val hk
    rwa [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
      show u.val = (p : ZMod m) from ZMod.coe_unitOfCoprime _ _] at he

/-- Inflating an odd character preserves both its sign and the value of
its primitive character at p when p is coprime to the original level. -/
theorem inflated_value (hm : m ∣ N) (hc : p.Coprime m)
    (χ : DirichletCharacter ℂ m) :
    changeLevel hm χ (-1) = χ (-1) ∧
    (changeLevel hm χ).primitiveCharacter (p : ZMod (changeLevel hm χ).conductor) =
      χ (p : ZMod m) := by
  constructor
  · have h := changeLevel_eq_cast_of_dvd χ hm (-1)
    simpa only [Units.val_neg,Units.val_one,ZMod.cast_neg hm,ZMod.cast_one hm] using h
  · have hh := primitiveCharacter_changeLevel_apply hm χ (p : ℤ)
    rw [primitiveCharacter_apply_of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hc),
      Int.cast_natCast,Int.cast_natCast] at hh
    exact hh
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
