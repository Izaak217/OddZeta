module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationDual
public import OddZeta.LogTwo
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rationality of a prime radical monomial forces the trivial exponent · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


variable {I : Type} [Fintype I] {p : I → Nat.Primes} {N : ℕ} [NeZero N]

/-- A product of distinct primes with bounded exponents cannot be a nontrivial
N-th power. The assertion is valid over the composite modulus N. -/
theorem prime_power (hp : Function.Injective p) (a : I → ZMod N) (n : ℕ)
    (h : n ^ N = ∏ i, (p i).val ^ (a i).val) : a = 0 := by
  have hn (i : I) (_ : i ∈ (univ : Finset I)) : (p i).val ^ (a i).val ≠ 0 :=
    pow_ne_zero _ (p i).property.ne_zero
  funext i
  have ht := congrArg (fun k : ℕ ↦ k.factorization (p i).val) h
  simp only [Nat.factorization_pow n, Nat.factorization_prod hn,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at ht
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji ↦ ?_),
    Nat.factorization_pow_self (p i).property] at ht
  · rw [Pi.zero_apply,← ZMod.natCast_zmod_val (a i),← ht, Nat.cast_mul,natCast_self,zero_mul]
  · rw [(p j).property.factorization_pow,Finsupp.single_apply,
      ite_eq_right (fun he ↦ hji (hp (Subtype.ext he)))]

/-- Raising the reciprocal radical to the common level recovers its prime. -/
theorem reciprocal_pow (q : Nat.Primes) (N : ℕ) [NeZero N] :
    (rad q.val N)⁻¹ ^ N = q.val := by
  rw [inv_pow,show rad q.val N ^ N = (q.val : AlgNumbers)⁻¹ from Subtype.ext (radial_pow _ _),
    inv_inv]

/-- A Galois-fixed radical monomial is integral and rational. Unique
factorization then detects every one of its exponents. -/
theorem fixed_monomial (hp : Function.Injective p) (a : I → ZMod N)
    (h : ∀ σ : Gamma, σ (∏ i, rad (p i).val N ^ (a i).val) =
      ∏ i, rad (p i).val N ^ (a i).val) : a = 0 := by
  let y := (∏ i, rad (p i).val N ^ (a i).val)⁻¹
  have hy : y ^ N = ((∏ i, (p i).val ^ (a i).val : ℕ) : AlgNumbers) := by
    rw [show y = (∏ i, rad (p i).val N ^ (a i).val)⁻¹ from rfl,
      ← prod_inv_distrib,← prod_pow,Nat.cast_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← inv_pow,← pow_mul,Nat.mul_comm (a i).val N,pow_mul,reciprocal_pow,Nat.cast_pow]
  have hi := IsIntegral.of_pow (R := ℤ) (NeZero.pos N)
    (show IsIntegral ℤ (y ^ N) from by rw [hy]; exact isIntegral_natCast _)
  obtain ⟨b,hb⟩ := LogTwo.fixed_integer hi (fun σ ↦ by
    unfold y
    rw [map_inv₀,h])
  rw [hb] at hy
  have ht : b ^ N = ((∏ i, (p i).val ^ (a i).val : ℕ) : ℤ) := by exact_mod_cast hy
  apply prime_power hp a b.natAbs
  rw [← Int.natAbs_pow,ht,Int.natAbs_natCast]

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
