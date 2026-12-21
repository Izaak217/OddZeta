module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFullList
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer cyclotomic values and the primitive prime order · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Polynomial

variable {m d ℓ : ℕ} {q : Nat.Primes}

/-- The positive integer obtained by evaluating a cyclotomic polynomial
at the ordinary prime q. -/
def cyclo (q : Nat.Primes) (m : ℕ) : ℕ :=
  (eval (q.val : ℤ) (cyclotomic m ℤ)).natAbs

/-- Positivity removes the absolute value over the integers. -/
theorem cyclo_int (q : Nat.Primes) (m : ℕ) :
    (cyclo q m : ℤ) = eval (q.val : ℤ) (cyclotomic m ℤ) := by
  have hp : (1 : ℤ) < q.val := by exact_mod_cast q.property.one_lt
  exact Int.natAbs_of_nonneg (cyclotomic_pos' m hp).le

/-- The positivity is strict, including at conductor one. -/
theorem cyclo_pos (q : Nat.Primes) (m : ℕ) : 0 < cyclo q m := by
  have hp : (1 : ℤ) < q.val := by exact_mod_cast q.property.one_lt
  have h := cyclotomic_pos' m hp
  rw [← cyclo_int] at h
  exact_mod_cast h

/-- Evaluation commutes with passage to complex numbers and to residue
rings, with the same rational integer on both sides. -/
theorem cyclo_cast (q : Nat.Primes) (m : ℕ) (R : Type*) [CommRing R] :
    (cyclo q m : R) = eval (q.val : R) (cyclotomic m R) := by
  have h := eval_intCast_map (Int.castRingHom R) (cyclotomic m ℤ) (q.val : ℤ)
  rw [map_cyclotomic, Int.cast_natCast, Int.cast_id, ← cyclo_int, map_natCast] at h
  exact h.symm

/-- Product over all orders dividing m. -/
theorem cyclo_prod (q : Nat.Primes) (hm : 0 < m) :
    (∏ d ∈ m.divisors, cyclo q d) = q.val ^ m - 1 := by
  have hi : ((∏ d ∈ m.divisors, cyclo q d : ℕ) : ℤ) = (q.val : ℤ) ^ m - 1 := by
    simp only [Nat.cast_prod, cyclo_int]
    rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hm, eval_sub,eval_pow,eval_X,eval_one]
  have h₁ : 1 ≤ q.val ^ m := one_le_pow₀ q.property.pos
  exact_mod_cast hi

/-- The cyclotomic value divides the corresponding geometric difference. -/
theorem cyclo_dvd (q : Nat.Primes) (hm : 0 < m) : cyclo q m ∣ q.val ^ m - 1 := by
  rw [← cyclo_prod q hm]
  exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)

/-- A proper divisor contributes its entire geometric difference
in addition to the order-m value. -/
theorem earlier_dvd (q : Nat.Primes) (hd : d ∣ m) (hlt : d < m) :
    (q.val ^ d - 1) * cyclo q m ∣ q.val ^ m - 1 := by
  have h := map_dvd (evalRingHom (q.val : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  simp only [coe_evalRingHom, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← cyclo_int] at h
  have h₁ : 1 ≤ q.val ^ d := one_le_pow₀ q.property.pos
  have h₂ : 1 ≤ q.val ^ m := one_le_pow₀ q.property.pos
  exact_mod_cast h

/-- Every prime divisor outside the conductor has exact order m. -/
theorem cyclo_order (hp : ℓ.Prime) (h : ℓ ∣ cyclo q m) (hn : ¬ℓ ∣ m) :
    orderOf (q.val : ZMod ℓ) = m := by
  have : Fact ℓ.Prime := ⟨hp⟩
  have : NeZero (m : ZMod ℓ) := ⟨fun hz => hn ((natCast_eq_zero_iff _ _).mp hz)⟩
  have h₀ := (natCast_eq_zero_iff _ _).mpr h
  rw [cyclo_cast] at h₀
  exact (isRoot_cyclotomic_iff.mp (show IsRoot (cyclotomic m (ZMod ℓ)) q.val from h₀)).eq_orderOf.symm

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
