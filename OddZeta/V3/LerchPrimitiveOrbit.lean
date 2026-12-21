module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveChanges
public import OddZeta.V3.LerchPrimitiveRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full orbit of an exact phase and its signed lift · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary Polynomial

variable {m : ℕ} [NeZero m] {x y z R : AlgNumbers} {q : Nat.Primes}

/-- The multiplier giving a primitive power sends the original phase there. -/
theorem primitive_conjugate (hx : IsPrimitiveRoot x m) (hz : IsPrimitiveRoot z m) :
    ∃ σ : Gamma, σ x = z := by
  obtain ⟨d, -, rfl⟩ := hx.eq_pow_of_pow_eq_one hz.pow_eq_one
  obtain ⟨σ,hσ⟩ := exists_multiplier ((hx.pow_iff_coprime (NeZero.pos m) d).mp hz)
  obtain ⟨i,rfl⟩ := ph_exists hx.pow_eq_one
  refine ⟨σ, ?_⟩
  rw [hσ m (dvd_refl _) i,mul_comm]
  apply Subtype.ext
  change stdAddChar ((d : ZMod m) * i) = stdAddChar i ^ d
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- Fixing a primitive phase fixes all m-th roots. -/
theorem fixes_of_primitive {σ : Gamma} (hx : IsPrimitiveRoot x m) (hf : σ x = x) :
    Fixes σ m := by
  intro z hz
  obtain ⟨d,-,rfl⟩ := hx.eq_pow_of_pow_eq_one hz
  rw [map_pow,hf]

omit [NeZero m] in
/-- The exact phase orbit factors the entire integer value. -/
theorem orbit_product (q : Nat.Primes) (hx : IsPrimitiveRoot x m) :
    (∏ z ∈ primitiveRoots m AlgNumbers, ((q.val : AlgNumbers) - z)) = cyclo q m := by
  simp only [cyclo_cast q m AlgNumbers, cyclotomic_eq_prod_X_sub_primitiveRoots hx,
    eval_prod, eval_sub, eval_X, eval_C]

/-- At an odd split conductor the signed lift is well-defined on the orbit. -/
theorem lift_fixed (hm : Odd m) (hc : ¬Changes q.val m) (hr : R ^ 2 = q.val)
    (hy : IsPrimitiveRoot (y ^ 2) m) {σ : Gamma} (hf : σ (y ^ 2) = y ^ 2) :
    σ (y / R) = y / R := by
  have h := fixes_of_primitive hy hf
  have hs : (σ R) ^ 2 = R ^ 2 := by rw [← map_pow,hr,map_natCast]
  rw [map_div₀,h.half hm hy.pow_eq_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hR|hR
  · rw [hR]
  · exact (hc ⟨σ, h, fun z hz ↦ transfer_neg hR (hz.trans hr.symm)⟩).elim

/-- Conjugates of the signed lift are indexed unambiguously by primitive
phases in the split case. -/
theorem lift_unique (hm : Odd m) (hc : ¬Changes q.val m) (hr : R ^ 2 = q.val)
    (hy : IsPrimitiveRoot (y ^ 2) m) {σ τ : Gamma} (hf : σ (y ^ 2) = τ (y ^ 2)) :
    σ (y / R) = τ (y / R) := by
  have h := lift_fixed hm hc hr hy (σ := σ.trans τ.symm)
    (by rw [AlgEquiv.trans_apply,hf,AlgEquiv.symm_apply_apply])
  exact τ.symm.injective (h.trans (τ.symm_apply_apply _).symm)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
