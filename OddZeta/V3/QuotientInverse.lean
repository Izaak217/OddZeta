module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientShort
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientInverse · v3.0.0

Shift windows §4.1, a finite alternative to the infinite expansion.
For Y=X^r the power (Y^4−1)^m vanishes modulo (X²+1)^m.
A finite polynomial identity therefore clears each inverse factor
with scalar denominator (1−t^4)^m, retaining every needed coefficient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- Index for a term of the finite inverse. The first coordinate is the
binomial index and the second is the exponent of the orbit shift. -/
abbrev Mode (m : ℕ) := Σ i : Fin (m + 1), Fin (4 * (m - i.val))

/-- Exponent of the scalar damping factor. -/
def weight {m : ℕ} (p : Mode m) : ℕ := 4 * p.1.val + p.2.val

/-- Signed binomial coefficient in the finite inverse. -/
def sign (R : Type*) [CommRing R] {m : ℕ} (p : Mode m) : R :=
  (-1 : R) ^ p.1.val * (m.choose p.1.val : R)

/-- Numerator of the inverse, written as a sum of individual modes. -/
def numerator (m : ℕ) (A Y : R) : R :=
  ∑ p : Mode m, A ^ weight p * (sign R p * Y ^ p.2.val)

/-- The single-block form of the finite inverse. -/
theorem block_sum (m : ℕ) (A Y : R) (i : Fin (m + 1)) :
    (∑ k : Fin (4 * (m - i.val)), A ^ weight (m := m) ⟨i,k⟩ *
      (sign R (m := m) ⟨i,k⟩ * Y ^ k.val)) =
      (-A ^ 4) ^ i.val * (m.choose i.val : R) *
        ∑ k ∈ range (4 * (m - i.val)), (A * Y) ^ k := by
  rw [← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [weight, sign]
  rw [pow_add, pow_mul, neg_pow, mul_pow A Y]
  ring

/-- A finite exact identity before passing to any quotient. -/
theorem clear_one (m : ℕ) (A Y : R) :
    numerator m A Y * (1 - A * Y) = (1 - A ^ 4) ^ m - A ^ (4*m) * (Y ^ 4 - 1) ^ m := by
  rw [numerator, Fintype.sum_sigma, sum_mul, show 1 - A ^ 4 = -A ^ 4 + 1 by ring,
    show Y ^ 4 - 1 = -1 + Y ^ 4 by ring, add_pow, add_pow, mul_sum, ← sum_sub_distrib,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [block_sum, mul_assoc, geom_sum_mul_neg, mul_sub, mul_one, one_pow, mul_one,
    neg_pow, mul_pow, ← pow_mul]
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have he : A ^ (4 * i.val) * A ^ (4 * (m - i.val)) = A ^ (4 * m) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hi]
  rw [← he, pow_mul Y]
  ring

variable {F : Type*} [Field F]

/-- The fourth power of any orbit generator is one at both circle nodes. -/
theorem fourth (r : ℕ) : circle F 1 ∣ (X ^ r) ^ 4 - 1 := by
  have h := sub_dvd_pow_sub_pow (X ^ 2 : F[X]) (C (-1)) (2 * r)
  rw [← map_pow, pow_mul (-1 : F), neg_one_sq, one_pow, map_one,
    ← pow_mul, show 2 * (2 * r) = r * 4 by omega, pow_mul] at h
  rw [circle, pow_one]
  exact h

/-- Numerator times filter is a scalar modulo the circle divisor. -/
theorem clear_circle (m r : ℕ) (a : F) :
    circle F m ∣ numerator m (C a) (X ^ r) * (1 - C a * X ^ r) - C ((1 - a ^ 4) ^ m) := by
  rw [clear_one, map_pow, map_sub, map_one, map_pow,
    sub_right_comm, sub_self, zero_sub, dvd_neg]
  have hd := pow_dvd_pow_of_dvd (fourth (F := F) r) m
  rw [circle, pow_one] at hd
  exact dvd_mul_of_dvd_right hd _

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
