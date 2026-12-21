module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveCyclo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Möbius inversion for normalized cyclotomic values · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {m : ℕ} {r : ℝ}

/-- Removing the leading powers of q converts each geometric difference
to a factor in the interval from zero to one. -/
theorem normalized_identity (q : Nat.Primes) (hm : 0 < m) :
    ∏ d ∈ m.divisors, ((cyclo q d : ℝ) / q.val ^ d.totient) =
      1 - ((q.val : ℝ)⁻¹) ^ m := by
  have hq : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  have ht : 1 ≤ q.val ^ m := one_le_pow₀ q.property.pos
  rw [prod_div_distrib, ← Nat.cast_prod, cyclo_prod q hm, Finset.prod_pow_eq_pow_sum,
    Nat.sum_totient,Nat.cast_sub ht,Nat.cast_pow,Nat.cast_one, inv_pow]
  field_simp

/-- The exact normalized Möbius product at an arbitrary positive index. -/
theorem normalized_product (q : Nat.Primes) (hm : 0 < m) :
    (cyclo q m : ℝ) / q.val ^ m.totient =
      ∏ d ∈ m.divisors, (1 - ((q.val : ℝ)⁻¹) ^ d) ^ μ (m / d) := by
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have hg (n : ℕ) (hn : 0 < n) : 1 - ((q.val : ℝ)⁻¹) ^ n ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) hn.ne').ne'
  have hf (n : ℕ) (_ : 0 < n) : (cyclo q n : ℝ) / q.val ^ n.totient ≠ 0 := by
    have h := cyclo_pos q n
    positivity
  have ht := (prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf hg).mp
    (fun _ hn => normalized_identity q hn) _ hm
  rw [← ht]
  exact Nat.prod_divisorsAntidiagonal' (fun i j => (1 - ((q.val : ℝ)⁻¹) ^ j) ^ μ i)

/-- Bounding every Möbius exponent by the full numerator can only
decrease this positive product. -/
theorem normalized_floor (q : Nat.Primes) (hm : 0 < m) :
    ∏ d ∈ m.divisors, (1 - ((q.val : ℝ)⁻¹) ^ d) ≤ (cyclo q m : ℝ) / q.val ^ m.totient := by
  rw [normalized_product q hm]
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have ht (d : ℕ) (hd : d ∈ m.divisors) : 0 < 1 - ((q.val : ℝ)⁻¹) ^ d :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp)
      (Nat.pos_of_mem_divisors hd).ne')
  refine prod_le_prod₀ (fun d hd => (ht d hd).le) fun d hd => ?_
  have hle : 1 - ((q.val : ℝ)⁻¹) ^ d ≤ 1 := sub_le_self _ (by positivity)
  rcases moebius_eq_or (m / d) with h | h | h
  · rw [h,zpow_zero]
    exact hle
  · rw [h,zpow_one]
  · rw [h,zpow_neg_one]
    exact hle.trans (one_le_inv₀ (ht d hd) |>.mpr hle)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
