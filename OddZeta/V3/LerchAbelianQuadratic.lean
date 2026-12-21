module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The canonical ordinary quadratic data · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Ordinary Rotation

/-- The actual absolute Galois element controlling one sign. -/
def flipOne (q : Nat.Primes) : Gamma := (global_sign q).choose

/-- The square root at the specified prime is negated. -/
theorem flipOne_self (q : Nat.Primes) : flipOne q (sqrtClass q) = -sqrtClass q := by
  rw [sqrtClass,map_inv₀,flipOne,(global_sign q).choose_spec q,ite_eq_left rfl,inv_neg]

/-- All the other prime square roots remain fixed. -/
theorem flipOne_other (q p : Nat.Primes) (hp : p ≠ q) :
    flipOne q (sqrtClass p) = sqrtClass p := by
  rw [sqrtClass,map_inv₀,flipOne,(global_sign q).choose_spec p,ite_eq_right hp]

/-- The corresponding linear map on brackets. -/
def flipLinear (q : Nat.Primes) : Brackets →ₗ[ℂ] Brackets :=
  (realizes (D := canonical) bracketTensor_universal (flipOne q)).choose

/-- The linear map acts by the genuine Galois action. -/
theorem flipLinear_spec (q : Nat.Primes) : Realizes canonical (flipOne q) (flipLinear q) :=
  (realizes (D := canonical) bracketTensor_universal (flipOne q)).choose_spec

/-- This constructs all actions and all inequalities in the ordinary
low-order tests, at every prime simultaneously. -/
def quadratic : Quadratic canonical where
  S := flipLinear
  prime q p := (flipLinear_spec q).prime p
  minus q := by
    rw [← sqrtClass_value]
    change flipLinear q (canonical.v ((sqrtClass q - 1 : AlgNumbers) : ℂ)) =
      canonical.v ((sqrtClass q + 1 : AlgNumbers) : ℂ)
    rw [flipLinear_spec q _ (sqrtClass_ne q).1,map_sub,map_one,flipOne_self,
      show -sqrtClass q - 1 = -(sqrtClass q + 1) by ring,
      Boundary.negate_bracket canonical _ (sqrtClass_ne q).2]
  plus q := by
    rw [← sqrtClass_value]
    change flipLinear q (canonical.v ((sqrtClass q + 1 : AlgNumbers) : ℂ)) =
      canonical.v ((sqrtClass q - 1 : AlgNumbers) : ℂ)
    rw [flipLinear_spec q _ (sqrtClass_ne q).2,map_add,map_one,flipOne_self,
      show -sqrtClass q + 1 = -(sqrtClass q - 1) by ring,
      Boundary.negate_bracket canonical _ (sqrtClass_ne q).1]
  other q p hp u hu := by
    rw [← sqrtClass_value]
    rcases sq_eq_one_iff.mp hu with rfl|rfl
    · change flipLinear q (canonical.v ((sqrtClass p - 1 : AlgNumbers) : ℂ)) =
        canonical.v ((sqrtClass p - 1 : AlgNumbers) : ℂ)
      rw [flipLinear_spec q _ (sqrtClass_ne p).1,map_sub,map_one,flipOne_other q p hp]
    · rw [sub_neg_eq_add]
      change flipLinear q (canonical.v ((sqrtClass p + 1 : AlgNumbers) : ℂ)) =
        canonical.v ((sqrtClass p + 1 : AlgNumbers) : ℂ)
      rw [flipLinear_spec q _ (sqrtClass_ne p).2,map_add,map_one,flipOne_other q p hp]
  transport q r := ⟨r.pull (flipOne q),rfl,canonical_transport r (flipLinear_spec q)⟩
  triangle := canonical_triangle

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
