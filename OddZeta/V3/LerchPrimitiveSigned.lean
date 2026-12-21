module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # SignOrbit conjugate products and the split factorization · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m : ℕ} {y R z : AlgNumbers} {q : Nat.Primes} {f : AlgNumbers → AlgNumbers}

/-- A signed orbit above the exact square phases, with a prescribed starting root. -/
structure SignOrbit (q : Nat.Primes) (m : ℕ) (R y : AlgNumbers) (f : AlgNumbers → AlgNumbers) : Prop where
  /-- The ordinary square root. -/
  square : R ^ 2 = q.val
  /-- Exact order of the square phase. -/
  primitive : IsPrimitiveRoot (y ^ 2) m
  /-- The signed values run through the Galois orbit. -/
  lifted : ∀ σ : Gamma, f (σ (y ^ 2)) = σ (y / R)

/-- The signed product before passage to a positive integer. -/
def signedProduct (m : ℕ) (R : AlgNumbers) (f : AlgNumbers → AlgNumbers) : AlgNumbers :=
  ∏ z ∈ primitiveRoots m AlgNumbers, (R - R * f z)

/-- In the split case the prescribed signed orbit exists. -/
theorem exists_signed [NeZero m] (hm : Odd m) (hc : ¬Changes q.val m) (hr : R ^ 2 = q.val)
    (hy : IsPrimitiveRoot (y ^ 2) m) : ∃ f, SignOrbit q m R y f := by
  let S (z : AlgNumbers) := ∃ σ : Gamma, σ (y ^ 2) = z
  let f (z : AlgNumbers) := if h : S z then h.choose (y / R) else 0
  refine ⟨f,hr,hy,fun σ ↦ ?_⟩
  have h : S (σ (y ^ 2)) := ⟨σ,rfl⟩
  rw [show f (σ (y ^ 2)) = h.choose (y / R) from dite_eq_left h]
  exact lift_unique hm hc hr hy h.choose_spec

namespace SignOrbit

variable (H : SignOrbit q m R y f)

include H

/-- The complementary lift is the opposite signed orbit. -/
theorem opposite : SignOrbit q m R (-y) (-f) := by
  refine ⟨H.square,by rw [neg_sq]; exact H.primitive, fun σ ↦ ?_⟩
  rw [neg_sq,Pi.neg_apply,H.lifted,neg_div,map_neg]

/-- The radical is invertible. -/
theorem nonzero : R ≠ 0 := by
  intro h
  have ht := H.square
  rw [h,zero_pow (by decide : 2 ≠ 0)] at ht
  exact Nat.cast_ne_zero.mpr q.property.ne_zero ht.symm

/-- At every primitive phase the signed value comes from a conjugate. -/
theorem conjugate [NeZero m] (hz : z ∈ primitiveRoots m AlgNumbers) :
    ∃ σ : Gamma, σ (y ^ 2) = z ∧ f z = σ (y / R) := by
  obtain ⟨σ,hσ⟩ := primitive_conjugate H.primitive ((mem_primitiveRoots (NeZero.pos m)).mp hz)
  exact ⟨σ,hσ,by rw [← hσ,H.lifted]⟩

/-- Rescaling the signed value by the original radical gives a square root
of the current phase. -/
theorem root [NeZero m] (hz : z ∈ primitiveRoots m AlgNumbers) : (R * f z) ^ 2 = z := by
  obtain ⟨σ,hσ,hf⟩ := H.conjugate hz
  have hn : (q.val : AlgNumbers) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  rw [hf,mul_pow,← map_pow,div_pow, H.square,map_div₀,map_natCast,hσ,
    mul_comm, div_mul_cancel₀ _ hn]

/-- The two signed factors multiply to the entire integer cyclotomic value. -/
theorem factorization [NeZero m] :
    signedProduct m R f * signedProduct m R (-f) = cyclo q m := by
  rw [signedProduct,signedProduct, ← prod_mul_distrib, ← orbit_product q H.primitive]
  refine prod_congr rfl fun z hz ↦ ?_
  rw [Pi.neg_apply,mul_neg,sub_neg_eq_add,mul_comm,← sq_sub_sq,H.square,H.root hz]

end SignOrbit

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
