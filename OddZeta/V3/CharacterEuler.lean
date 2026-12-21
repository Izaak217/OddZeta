module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterInflation
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The imprimitive Euler factors at a common level · v3.0.0

The product contains each new prime exactly once, regardless of how
many times it divides the quotient of levels. This gives the numerical
formula (7) of the character audit, including the conductor-one case.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter Cube HurwitzZeta

variable {m k N w p : ℕ}

/-- Evaluation at a prime after raising a level by an arbitrary factor. -/
theorem at_prime (χ : DirichletCharacter ℂ m) (k : ℕ) (hp : p.Prime) :
    changeLevel (dvd_mul_right m k) χ (p : ZMod (m*k)) =
      if p ∣ k then 0 else χ (p : ZMod m) := by
  have hu : IsUnit (p : ZMod (m*k)) ↔ p.Coprime m ∧ ¬ p ∣ k := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right, hp.coprime_iff_not_dvd (n := k)]
  split
  next h => exact MulChar.map_nonunit _ (fun u => (hu.mp u).2 h)
  next h =>
    by_cases hc : p.Coprime m
    · have hv := hu.mpr ⟨hc, h⟩
      rw [← hv.unit_spec, changeLevel_eq_cast_of_dvd, hv.unit_spec,
        ZMod.cast_natCast (dvd_mul_right m k)]
    · rw [MulChar.map_nonunit _ (fun u => hc (hu.mp u).1),
        MulChar.map_nonunit _ (fun u => hc ((ZMod.isUnit_iff_coprime p m).mp u))]

/-- A single factor in the Fourier coefficient. -/
def factor (χ : DirichletCharacter ℂ m) (w p : ℕ) : ℂ :=
  1 - χ (p : ZMod m) * (p : ℂ) ^ (w-1)

/-- The factor is trivial at a prime of the original level. -/
theorem factor_eq_one (χ : DirichletCharacter ℂ m) (w : ℕ) (hp : p.Prime) (hd : p ∣ m) :
    factor χ w p = 1 := by
  have hu : ¬ IsUnit (p : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
    exact not_not.mpr hd
  rw [factor, χ.map_nonunit hu, zero_mul, sub_zero]

/-- In positive exponent the possible nontrivial factor never vanishes. -/
theorem factor_ne (χ : DirichletCharacter ℂ m) (hp : p.Prime) (hw : 1 < w) :
    factor χ w p ≠ 0 := by
  by_cases hu : IsUnit (p : ZMod m)
  · intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    have he' : ‖χ (p : ZMod m)‖ = 1 := χ.unit_norm_eq_one hu.unit
    rw [norm_one, norm_mul, he', one_mul, norm_pow, Complex.norm_natCast] at he
    exact (one_lt_pow₀ (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
      (Nat.sub_pos_of_lt hw).ne').ne he
  · rw [factor, χ.map_nonunit hu, zero_mul, sub_zero]
    exact one_ne_zero

/-- Passing through a repeated prime does not insert a second factor. -/
theorem factors_step (χ : DirichletCharacter ℂ m) (w : ℕ) (hk : k ≠ 0) (hp : p.Prime) :
    factor (changeLevel (dvd_mul_right m k) χ) w p *
      ∏ q ∈ k.primeFactors, factor χ w q =
      ∏ q ∈ (k*p).primeFactors, factor χ w q := by
  rw [Nat.primeFactors_mul hk hp.ne_zero, hp.primeFactors, union_comm, singleton_union]
  by_cases h : p ∣ k
  · rw [insert_eq_of_mem (hp.mem_primeFactors h hk), factor, at_prime χ k hp,
      ite_eq_left h, zero_mul, sub_zero, one_mul]
  · have h' : p ∉ k.primeFactors := fun hp' => h (Nat.dvd_of_mem_primeFactors hp')
    rw [prod_insert h', factor, at_prime χ k hp, ite_eq_right h]
    rfl

variable [NeZero m] [NeZero N]

/-- Iteration of the one-prime identity, keeping a separate variable for
the target level. -/
theorem total_mul (χ : DirichletCharacter ℂ m) (hw : 1 < w) (h : m ∣ N)
    (d : ℕ) (hd : m*d = N) :
    (d : ℂ) ^ (w-1) * total (changeLevel h χ) w =
      (∏ q ∈ d.primeFactors, factor χ w q) * total χ w := by
  induction d using Nat.strong_induction_on generalizing N with
  | ind d ih =>
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact NeZero.ne N (hd.symm.trans (mul_zero _))
    by_cases ho : d = 1
    · subst d
      rw [mul_one] at hd
      subst N
      rw [Nat.cast_one, one_pow, changeLevel_self, Nat.primeFactors_one, prod_empty]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd ho
    have hk : k ≠ 0 := fun he => hd0 (by rw [he, mul_zero])
    let : NeZero k := ⟨hk⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    have hk' : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos k)
    have hi := ih k hk' (dvd_mul_right m k) rfl
    rw [mul_comm p k, ← mul_assoc] at hd
    subst N
    rw [mul_comm p k, Nat.cast_mul, mul_pow, changeLevel_trans χ (dvd_mul_right m k)
      (dvd_mul_right (m*k) p), mul_assoc, prime_step _ hp hw]
    rw [mul_left_comm, hi, ← mul_assoc, ← factors_step χ w hk hp]
    rfl

/-- After omission of the primes already in the level, the quotient and
the larger level give exactly the same product. -/
theorem factors_eq (χ : DirichletCharacter ℂ m) (w d : ℕ) (hd : m*d = N) :
    (∏ q ∈ d.primeFactors, factor χ w q) =
      ∏ q ∈ N.primeFactors \ m.primeFactors, factor χ w q := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact NeZero.ne N (hd.symm.trans (mul_zero _))
  rw [← hd, Nat.primeFactors_mul (NeZero.ne m) hd0]
  symm
  apply prod_subset
  · intro q hq
    obtain ⟨hu, hm⟩ := mem_sdiff.mp hq
    exact (mem_union.mp hu).resolve_left hm
  · intro q hq hn
    have hh : q ∈ m.primeFactors := by
      by_contra he
      exact hn (mem_sdiff.mpr ⟨mem_union_right _ hq, he⟩)
    exact factor_eq_one χ w (Nat.prime_of_mem_primeFactors hh)
      (Nat.dvd_of_mem_primeFactors hh)

/-- Restriction to the unit group in the numerical normalization. -/
theorem unit_sum (χ : DirichletCharacter ℂ m) (hw : 1 < w) :
    ∑ a : (ZMod m)ˣ, χ a * expZeta (ZMod.toAddCircle a.val) w = total χ w := by
  unfold total
  simp_rw [period_eq _ hw]
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
  intro a ha
  rw [χ.map_nonunit (show ¬ IsUnit a from fun h => ha ⟨h.unit, h.unit_spec⟩), zero_mul]

/-- Primitive Gauss evaluation without a parity restriction. -/
theorem primitive_total {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hw : 1 < w) :
    total χ⁻¹ w = gauss χ * χ.LFunction w := by
  rw [← unit_sum χ⁻¹ hw]
  have hreg : (w : ℂ) ≠ 1 := by exact_mod_cast hw.ne'
  simp_rw [← fun a : ZMod m => ZMod.LFunction_stdAddChar_eq_expZeta a w (Or.inr hreg)]
  unfold LFunction ZMod.LFunction
  simp_rw [← mul_assoc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ a : (ZMod m)ˣ, χ⁻¹ a * ZMod.stdAddChar (k * a.val)) *
        ((m : ℂ) ^ (-(w : ℂ)) * hurwitzZeta (ZMod.toAddCircle k) w) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro a _
          rw [mul_comm a.val k]
          ring
    _ = _ := by rw [gauss_frequency hχ]; ring

/-- Explicit algebraic coefficient of a primitive L-value at level N. -/
def multiplier (χ : DirichletCharacter ℂ m) (N w : ℕ) : ℂ :=
  ((↑(N/m) : ℂ) ^ (w-1))⁻¹ * gauss χ *
    ∏ q ∈ N.primeFactors \ m.primeFactors, factor χ⁻¹ w q

/-- Its nonvanishing only uses primitivity, divisibility and positive
exponent in every factor. -/
theorem multiplier_ne {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (h : m ∣ N)
    (hw : 1 < w) : multiplier χ N w ≠ 0 := by
  have hn : N/m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos m)).ne'
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)))
    (gauss_ne hχ)) (prod_ne_zero_iff.mpr fun q hq => ?_)
  exact factor_ne χ⁻¹ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1) hw

/-- Formula (7). Both the Dirichlet function and the additive L-function
are the actual complex values at the designated integral weight. -/
theorem euler {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (h : m ∣ N)
    (hw : 1 < w) :
    ∑ a : (ZMod N)ˣ, (changeLevel h χ)⁻¹ a * expZeta (ZMod.toAddCircle a.val) w =
      multiplier χ N w * χ.LFunction w := by
  have hd := Nat.mul_div_cancel' h
  have he := total_mul χ⁻¹ hw h _ hd
  rw [factors_eq χ⁻¹ w _ hd, primitive_total hχ hw, map_inv] at he
  have hn : N/m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos m)).ne'
  rw [unit_sum _ hw, ← inv_mul_cancel_left₀ (pow_ne_zero (w-1) (Nat.cast_ne_zero.mpr hn))
    (total (changeLevel h χ)⁻¹ w), he, multiplier]
  ring

/-- The scalar is algebraic and therefore allowed by the comparison. -/
theorem multiplier_mem (χ : DirichletCharacter ℂ m) (N w : ℕ) :
    multiplier χ N w ∈ AlgNumbers := by
  refine AlgNumbers.mul_mem (AlgNumbers.mul_mem
    (AlgNumbers.inv_mem (AlgNumbers.toSubfield.pow_mem (AlgNumbers.natCast_mem (N/m)) (w-1))) (gauss_mem χ))
    (AlgNumbers.prod_mem fun p _ => ?_)
  exact AlgNumbers.sub_mem AlgNumbers.one_mem (AlgNumbers.mul_mem (char_mem χ⁻¹ _)
    (AlgNumbers.toSubfield.pow_mem (AlgNumbers.natCast_mem _) _))

/-- Every character at the common level has a nonzero coefficient before
the parity projection. -/
theorem euler_ne (χ : DirichletCharacter ℂ N) (hw : 1 < w) :
    ∑ a : (ZMod N)ˣ, χ⁻¹ a * expZeta (ZMod.toAddCircle a.val) w ≠ 0 := by
  have h : χ.conductor ∣ N := χ.conductor_dvd_level
  have : NeZero χ.conductor := ⟨fun he => NeZero.ne N (zero_dvd_iff.mp (he ▸ h))⟩
  have hp := χ.primitiveCharacter_isPrimitive
  have he := euler hp h hw
  rw [χ.changeLevel_primitiveCharacter] at he
  rw [he]
  apply mul_ne_zero (multiplier_ne hp h hw)
  apply LFunction_ne_zero_of_one_le_re
  · exact Or.inr (by exact_mod_cast hw.ne')
  · rw [Complex.natCast_re]
    exact_mod_cast hw.le

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

