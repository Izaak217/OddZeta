module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodHarmonic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Two raising formulas for symmetric-power matrix coefficients · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period

open Elliptic Polynomial Finset

variable {K : Type} [Field K]

/-- The marked linear form has derivative its lower entry. -/
theorem derivative_pencil (v : K × K) : derivative (pencil v) = C v.2 := by
  simp [pencil, derivative_mul]

/-- Resolving the lower left entry by raising the first exponent and
taking a single contraction of the two columns. -/
theorem left_derivative (A : Mat K) (r s : ℕ) :
    derivative (pencil A.1 ^ (r+1) * pencil A.2 ^ s) =
    C (((r : K) + 1 + s) * A.1.2) * (pencil A.1 ^ r * pencil A.2 ^ s) +
    C ((s : K) * det A) * (pencil A.1 ^ r * pencil A.2 ^ (s-1)) := by
  have he : pencil A.1 * C A.2.2 = C A.1.2 * pencil A.2 + C (det A) := by
    simp [pencil, det]
    ring
  rw [derivative_mul, derivative_pow_succ, derivative_pow, derivative_pencil, derivative_pencil]
  cases s with
  | zero => simp; ring
  | succ s =>
    rw [Nat.succ_sub_one, pow_succ _ r, pow_succ _ s, Nat.cast_succ]
    simp only [map_mul, map_add, map_one]
    linear_combination (C (s : K) + 1) * pencil A.1 ^ r * pencil A.2 ^ s * he

/-- A column swap reverses the alternating contraction. -/
theorem right_derivative (A : Mat K) (r s : ℕ) :
    derivative (pencil A.1 ^ r * pencil A.2 ^ (s+1)) =
    C (((s : K) + 1 + r) * A.2.2) * (pencil A.1 ^ r * pencil A.2 ^ s) -
    C ((r : K) * det A) * (pencil A.1 ^ (r-1) * pencil A.2 ^ s) := by
  have h := left_derivative (A.2, A.1) s r
  have hd : det (A.2, A.1) = -det A := by simp [det]
  rw [hd] at h
  simpa only [mul_comm (pencil A.2 ^ _) (pencil A.1 ^ _), mul_neg, map_neg, neg_mul,
    sub_eq_add_neg] using h

/-- Coefficient extraction in the left raising equation. -/
theorem raise_left (A : Mat K) (r s k : ℕ) :
    component (r+1) s (k+1) A * (k+1 : K) =
    ((r : K)+1+s) * A.1.2 * component r s k A +
    (s : K) * det A * component r (s-1) k A := by
  simp only [component, ← coeff_derivative, left_derivative, coeff_add, coeff_C_mul]

/-- Coefficient extraction in the right raising equation. -/
theorem raise_right (A : Mat K) (r s k : ℕ) :
    component r (s+1) (k+1) A * (k+1 : K) =
    ((s : K)+1+r) * A.2.2 * component r s k A -
    (r : K) * det A * component (r-1) s k A := by
  simp only [component, ← coeff_derivative, right_derivative, coeff_sub, coeff_C_mul]

end OddZeta.V3.Period

#lint+ docBlameThm
