module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveSigned
public import OddZeta.LogTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Descent of each signed product to a rational integer · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


namespace SignOrbit

variable {m : ℕ} [NeZero m] {y R z : AlgNumbers} {q : Nat.Primes} {f : AlgNumbers → AlgNumbers}
    (H : SignOrbit q m R y f)

include H

/-- The unsigned radical is integral, and each rescaled conjugate is a root of unity. -/
theorem integral : IsIntegral ℤ (signedProduct m R f) := by
  have hr : IsIntegral ℤ R :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [H.square]; exact isIntegral_natCast _)
  refine IsIntegral.prod _ fun z hz ↦ hr.sub (IsIntegral.of_pow (by decide : 0 < 2) ?_)
  rw [H.root hz]
  refine IsIntegral.of_pow (NeZero.pos m) ?_
  rw [((mem_primitiveRoots (NeZero.pos m)).mp hz).pow_eq_one]
  exact isIntegral_one

/-- Each change of embedding acts compatibly on the lift and the phase. -/
theorem equivariant (σ : Gamma) (hz : z ∈ primitiveRoots m AlgNumbers) :
    f (σ z) = σ (f z) := by
  obtain ⟨τ,rfl,hτ⟩ := H.conjugate hz
  rw [hτ]
  exact H.lifted (τ.trans σ)

/-- The product of the unscaled linear factors is fixed by Galois. -/
theorem fixed_unscaled (σ : Gamma) :
    σ (∏ z ∈ primitiveRoots m AlgNumbers, (1 - f z)) =
      ∏ z ∈ primitiveRoots m AlgNumbers, (1 - f z) := by
  have hm := NeZero.pos m
  have hp (τ : Gamma) (z : AlgNumbers) (hz : z ∈ primitiveRoots m AlgNumbers) :
      τ z ∈ primitiveRoots m AlgNumbers :=
    (mem_primitiveRoots hm).mpr (((mem_primitiveRoots hm).mp hz).map_of_injective τ.injective)
  rw [map_prod]
  refine prod_bij' (fun z _ ↦ σ z) (fun z _ ↦ σ.symm z) (hp σ) (hp σ.symm)
    (fun z _ ↦ σ.symm_apply_apply z) (fun z _ ↦ σ.apply_symm_apply z) ?_
  intro z hz
  rw [map_sub,map_one,H.equivariant σ hz]

/-- The even number of phases cancels the remaining radical sign. -/
theorem fixed (hm : 3 ≤ m) (σ : Gamma) :
    σ (signedProduct m R f) = signedProduct m R f := by
  have he : signedProduct m R f = R ^ m.totient *
      (∏ z ∈ primitiveRoots m AlgNumbers, (1 - f z)) := by
    unfold signedProduct
    simp only [← mul_one_sub,prod_mul_distrib,prod_const,H.primitive.card_primitiveRoots]
  rw [he,map_mul,H.fixed_unscaled]
  obtain ⟨k,hk⟩ := Nat.totient_even hm
  rw [hk,← two_mul,pow_mul,H.square,map_pow,map_natCast]

/-- The resulting signed product is an actual integer. -/
theorem integer (hm : 3 ≤ m) : ∃ a : ℤ, signedProduct m R f = a :=
  LogTwo.fixed_integer H.integral (H.fixed hm)

/-- Opposite lifts factor the rational cyclotomic value, including all
prime powers, after taking the two absolute values. -/
theorem integers (hm : 3 ≤ m) :
    ∃ a b : ℤ, signedProduct m R f = a ∧ signedProduct m R (-f) = b ∧
      a.natAbs * b.natAbs = cyclo q m := by
  obtain ⟨a,ha⟩ := H.integer hm
  obtain ⟨b,hb⟩ := H.opposite.integer hm
  have he := H.factorization
  rw [ha,hb] at he
  have ht : a * b = (cyclo q m : ℤ) := by exact_mod_cast he
  exact ⟨a,b,ha,hb,by rw [← Int.natAbs_mul,ht,Int.natAbs_natCast]⟩

end SignOrbit

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
