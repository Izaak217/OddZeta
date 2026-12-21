module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryFourier
public import OddZeta.V3.LerchValuations
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive reduction and the unique sign seen by a valuation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod


namespace Boundary

variable {m f p : ℕ} [NeZero m] [NeZero f]
  {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- The algebraic integers in the chosen complex embedding. -/
abbrev Integers := integralClosure ℤ ℂ

/-- The positive square root, regarded as an algebraic integer. -/
def root (p : ℕ) : Integers :=
  ⟨(Real.sqrt p : ℂ), by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    exact isIntegral_natCast p⟩

/-- The square of the integral lift is exactly the damping denominator. -/
theorem root_sq (p : ℕ) : root p ^ 2 = p := by
  apply Subtype.ext
  change (Real.sqrt p : ℂ) ^ 2 = ((p : Integers) : ℂ)
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  simp

/-- Both signs in a phase fiber are algebraic integers. -/
def sign (j : ZMod m) (r : ZMod 2) : Integers :=
  ⟨phaseRoot j r, by
    apply IsIntegral.of_pow (Nat.mul_pos (by decide : 0 < 2) (NeZero.pos m))
    rw [pow_mul, phaseRoot_pow, phase_pow_period]
    exact isIntegral_one⟩

/-- The integral sign has order dividing twice the displayed modulus. -/
theorem sign_pow (j : ZMod m) (r : ZMod 2) : sign j r ^ (2 * m) = 1 := by
  apply Subtype.ext
  change phaseRoot j r ^ (2 * m) = 1
  rw [pow_mul, phaseRoot_pow, phase_pow_period]

/-- Reduction over a field of residual characteristic prime to n is injective on
the n-th roots of unity. The geometric sum proves this without a choice of generator. -/
theorem distinct {R F : Type} [CommRing R] [IsDomain R] [Field F]
    (ρ : R →+* F) {n : ℕ} (hn : (n : F) ≠ 0) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : ρ x = ρ y) : x = y := by
  by_contra h
  have hs := geom_sum₂_mul x y n
  rw [hx, hy, sub_self] at hs
  have ht := congrArg ρ ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr h))
  simp only [map_sum, map_pow, map_mul, map_zero, he, geom_sum₂_self] at ht
  have hn' : n ≠ 0 := fun h0 => hn (by rw [h0, Nat.cast_zero])
  have hy' : ρ y ≠ 0 := by
    intro h0
    have hz := congrArg ρ hy
    rw [map_pow, map_one, h0, zero_pow hn'] at hz
    exact zero_ne_one hz
  exact mul_ne_zero hn (pow_ne_zero _ hy') ht

/-- A prime place at which the residue of p has multiplicative order exactly m.
The valuation condition is the usual reduction criterion on integral factors.
No assertion about which conductor, phase, or sign can contribute is included. -/
structure Place (D : Places V P) (p m : ℕ) where
  /-- Residue field, allowing an algebraic closure. -/
  F : Type
  /-- The residue field operations. -/
  [field : Field F]
  /-- The reduction homomorphism. -/
  ρ : Integers →+* F
  /-- A place inducing the reduction. -/
  r : P
  /-- This place is away from the damping prime. -/
  away : (D.below r).val ≠ p
  /-- The residue characteristic is prime to the doubled conductor. -/
  good : ((2 * m : ℕ) : F) ≠ 0
  /-- The rational prime is a primitive divisor at m. -/
  order : orderOf (p : F) = m
  /-- On the nonzero integral factors in the formula, positive valuation means
  congruence to the chosen square root. -/
  reduces : ∀ {f : ℕ} [NeZero f] (j : ZMod f) (s : ZMod 2),
    D.valuation r (D.v ((Real.sqrt p : ℂ) - phaseRoot j s)) ≠ 0 ↔ ρ (sign j s) = ρ (root p)

attribute [instance] Place.field

namespace Place

variable (R : Place D p m)

/-- A particular sign tested by this prime. -/
def Hit (j : ZMod f) (s : ZMod 2) : Prop := R.ρ (sign j s) = R.ρ (root p)

omit [NeZero m] in
/-- Any sign seen at this place has a modulus divisible by m. -/
theorem divides {j : ZMod f} {s : ZMod 2} (hh : R.Hit j s) : m ∣ f := by
  rw [← R.order, orderOf_dvd_iff_pow_eq_one]
  rw [← map_natCast R.ρ, ← root_sq, map_pow, ← show R.ρ (sign j s) = _ from hh,
    ← pow_mul, ← map_pow, sign_pow, map_one]

omit [NeZero m] in
/-- A smaller conductor contributes zero, including its nonprimitive phases. -/
theorem lower (hf : f < m) (j : ZMod f) (s : ZMod 2) :
    D.valuation R.r (D.v ((Real.sqrt p : ℂ) - phaseRoot j s)) = 0 := by
  by_contra h
  exact hf.not_ge (Nat.le_of_dvd (NeZero.pos _) (R.divides ((R.reduces j s).mp h)))

/-- At the current conductor both labels are forced, including the square-root sign. -/
theorem unique {j j' : ZMod m} {s s' : ZMod 2} (hh : R.Hit j s) (hh' : R.Hit j' s') :
    j = j' ∧ s = s' := by
  have he : phaseRoot j s = phaseRoot j' s' :=
    congrArg (fun x : Integers => (x : ℂ))
      (distinct R.ρ R.good (sign_pow j s) (sign_pow j' s') (Eq.trans hh (Eq.symm hh')))
  have hj := injective_stdAddChar (show stdAddChar j = stdAddChar j' by
    rw [← phaseRoot_pow j s, he, phaseRoot_pow])
  subst j'
  exact ⟨rfl, (phaseRoot_unique j (phaseRoot_pow j s')).unique he rfl⟩

omit [NeZero m] in
/-- The whole lower conductor row vanishes at this place. -/
theorem lower_class (hf : f < m) (h : ℕ) (c : ZMod f → ℂ) :
    D.valuation R.r (endpointClass D.v p h c) = 0 := by
  simp only [endpointClass, map_sum, _root_.map_smul, R.lower hf, smul_zero, sum_const_zero]

/-- The normalized conductor row at a tested sign, including its common nonzero
valuation factor. This formula holds for arbitrary periodic profiles. -/
theorem hit_class {j : ZMod m} {s : ZMod 2} (hh : R.Hit j s)
    (h : ℕ) (c : ZMod m → ℂ) :
    D.valuation R.r (endpointClass D.v p h c) =
      coefficients m c j * (phaseRoot j s ^ h)⁻¹ *
        D.valuation R.r (D.v ((Real.sqrt p : ℂ) - phaseRoot j s)) := by
  simp only [endpointClass, map_sum, _root_.map_smul, smul_eq_mul]
  rw [sum_eq_single j]
  · rw [sum_eq_single s]
    · intro u _ hu
      have hz : D.valuation R.r (D.v ((Real.sqrt p : ℂ) - phaseRoot j u)) = 0 := by
        by_contra h'
        exact hu (R.unique ((R.reduces j u).mp h') hh).2
      rw [hz, mul_zero]
    · simp
  · intro k _ hk
    refine sum_eq_zero fun t _ => ?_
    have hz : D.valuation R.r (D.v ((Real.sqrt p : ℂ) - phaseRoot k t)) = 0 := by
      by_contra h'
      exact hk (R.unique ((R.reduces k t).mp h') hh).1
    rw [hz, mul_zero]
  · simp

end Place

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
