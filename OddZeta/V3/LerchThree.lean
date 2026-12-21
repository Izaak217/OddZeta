module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchValuations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive negative-discriminant three character · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open DirichletCharacter
open scoped ComplexConjugate

/-- The odd quadratic sign table modulo three. -/
def thirdSigns (a : ZMod 3) : ℤ :=
  if a = 1 then 1 else if a = -1 then -1 else 0

/-- The integral character with this sign table, including the zero class. -/
def thirdIntegral : DirichletCharacter ℤ 3 where
  toFun := thirdSigns
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

/-- The primitive quadratic character of negative discriminant three. -/
def chiThree : DirichletCharacter ℂ 3 := thirdIntegral.ringHomComp (Int.castRingHom ℂ)

/-- The negative class has value minus one. -/
theorem chiThree_two : chiThree 2 = -1 := by
  change (thirdSigns 2 : ℂ) = _
  rw [show thirdSigns 2 = -1 by decide, Int.cast_neg, Int.cast_one]

/-- The zero class is the actual term of index zero in this twist. -/
theorem chiThree_zero : chiThree 0 = 0 := by
  change (thirdSigns 0 : ℂ) = _
  rw [show thirdSigns 0 = 0 by decide, Int.cast_zero]

/-- Primitivity follows from the nontrivial value at the class of two. -/
theorem chiThree_primitive : chiThree.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hne
  have hc := ((Nat.dvd_prime Nat.prime_three).mp chiThree.conductor_dvd_level).resolve_right hne
  obtain ⟨hdf, χ, he⟩ := chiThree.factorsThrough_conductor
  have hh := changeLevel_eq_cast_of_dvd χ hdf (ZMod.unitOfCoprime 2 (by decide))
  have hcast : ((2 : ℕ) : ZMod chiThree.conductor) = 1 := by
    rw [hc]
    exact Subsingleton.elim _ _
  rw [← he, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdf, hcast, map_one, Nat.cast_ofNat,
    chiThree_two] at hh
  norm_num at hh

/-- The root with positive imaginary part. -/
def omegaThree : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

/-- The two roots satisfy the linear and multiplicative identities of the cubic orbit. -/
theorem omegaThree_sum : omegaThree + conj omegaThree = -1 := by
  simp only [omegaThree, map_div₀, map_add, map_neg, map_one, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Multiplication of the two phases gives one. -/
theorem omegaThree_mul : omegaThree * conj omegaThree = 1 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  simp only [omegaThree, map_div₀, map_add, map_neg, map_one, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  linear_combination -(Complex.I ^ 2 / 4) * hs - (3 / 4 : ℂ) * Complex.I_sq

/-- The second root is the square of the first one. -/
theorem omegaThree_sq : omegaThree ^ 2 = conj omegaThree := by
  linear_combination (omegaThree - 1) * omegaThree_sum - omegaThree_mul

/-- The two order-three phases are in the unit circle. -/
theorem omegaThree_norm : ‖omegaThree‖ = 1 := by
  have he := congrArg norm omegaThree_mul
  rw [norm_mul, RCLike.norm_conj, norm_one] at he
  nlinarith [norm_nonneg omegaThree]

/-- The exact character expansion into two additive phases, valid also at index zero. -/
theorem chiThree_phase (n : ℕ) :
    (omegaThree - conj omegaThree) * chiThree n =
      omegaThree ^ n - conj omegaThree ^ n := by
  have hc : omegaThree ^ 3 = 1 := by
    rw [pow_succ', omegaThree_sq, omegaThree_mul]
  have hc' : conj omegaThree ^ 3 = 1 := by rw [← map_pow, hc, map_one]
  have hs : conj omegaThree ^ 2 = omegaThree := by
    rw [← map_pow, omegaThree_sq, starRingEnd_self_apply]
  rw [pow_eq_pow_mod n hc, pow_eq_pow_mod n hc', ← ZMod.natCast_mod n 3]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · rw [h, Nat.cast_zero, chiThree_zero, mul_zero, pow_zero, pow_zero, sub_self]
  · rw [h, Nat.cast_one, map_one, mul_one, pow_one, pow_one]
  · rw [h, Nat.cast_ofNat, chiThree_two, omegaThree_sq, hs]
    ring

/-- The shifted denominator introduces the inverse phase at positive index one.
This identity works at every positive order. -/
theorem chiThree_li {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    (omegaThree - conj omegaThree) * (z * twist chiThree z k 1) =
      conj omegaThree * li (z * omegaThree) k -
      omegaThree * li (z * conj omegaThree) k := by
  have h : ‖z * omegaThree‖ < 1 := by rw [norm_mul, omegaThree_norm, mul_one]; exact hz
  have h' : ‖z * conj omegaThree‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj, omegaThree_norm, mul_one]
    exact hz
  rw [twist, ← tsum_mul_left, ← tsum_mul_left, li, li, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_li h k).mul_left (conj omegaThree)).tsum_sub
      ((summable_li h' k).mul_left omegaThree)]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_one, ← mul_assoc z, mul_comm z (chiThree _), mul_assoc (chiThree _),
    ← mul_assoc, chiThree_phase, mul_pow, mul_pow, pow_succ z, pow_succ omegaThree,
    pow_succ (conj omegaThree)]
  linear_combination
    (-(omegaThree ^ n - conj omegaThree ^ n) * z ^ n * z / ((n : ℂ) + 1) ^ k) *
      omegaThree_mul

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
