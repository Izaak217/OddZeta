module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTurn
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientAngles · v3.0.0

The leading circle functional has rational angular parameter q.
One row turn acts by a quarter rotation on its two coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

/-- First coordinate after n quarter turns of the rational axis (1,q). -/
def axisA (q : ℚ) (n : ℕ) : ℚ :=
  (-1) ^ (n/2) * (if n % 2 = 0 then 1 else -q)

/-- Second coordinate after n quarter turns of the rational axis (1,q). -/
def axisB (q : ℚ) (n : ℕ) : ℚ :=
  (-1) ^ (n/2) * (if n % 2 = 0 then q else 1)

/-- Single quarter rotation. -/
theorem axes_next (q : ℚ) (n : ℕ) :
    axisA q (n+1) = -axisB q n ∧ axisB q (n+1) = axisA q n := by
  rcases Nat.mod_two_eq_zero_or_one n with he|he
  · simp [axisA, axisB, he, show (n+1)%2 = 1 by omega, show (n+1)/2 = n/2 by omega]
  simp [axisA, axisB, he, show (n+1)%2 = 0 by omega, show (n+1)/2 = n/2+1 by omega, pow_succ]

/-- Two turns reverse the entire axis. -/
theorem axes_pair (q : ℚ) (n : ℕ) :
    axisA q (n+2) = -axisA q n ∧ axisB q (n+2) = -axisB q n := by
  simp only [show n+2 = n+1+1 by omega, (axes_next q _).1, (axes_next q _).2,
    and_self]

/-- Even displacements act by a common sign. -/
theorem axes_even (q : ℚ) (n k : ℕ) :
    axisA q (n+2*k) = (-1)^k * axisA q n ∧
    axisB q (n+2*k) = (-1)^k * axisB q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (axes_pair q _).1, (axes_pair q _).2, ih.1, ih.2,
      pow_succ]
    simp

/-- The origin index enters only through its class modulo four. -/
theorem axes_mod (q : ℚ) (n i : ℕ) :
    axisA q (n+i) = axisA q (n%4+i) ∧ axisB q (n+i) = axisB q (n%4+i) := by
  have h := axes_even q (n%4+i) (2*(n/4))
  rw [show n%4+i+2*(2*(n/4)) = n+i by omega, pow_mul, neg_one_sq, one_pow,
    one_mul, one_mul] at h
  exact h

/-- An odd step makes the next row a quarter turn up to a common sign. -/
theorem axes_odd {h : ℕ} (hh : Odd h) (q : ℚ) (n : ℕ) :
    axisA q (n+h) = (-1)^(h/2) * (-axisB q n) ∧
    axisB q (n+h) = (-1)^(h/2) * axisA q n := by
  have ht := axes_even q (n+1) (h/2)
  obtain ⟨k, hk⟩ := hh
  rw [show n+1+2*(h/2) = n+h by omega, (axes_next q _).1, (axes_next q _).2] at ht
  exact ht

/-- Complex notation for evaluation of the filter on the quarter circle. -/
theorem axis_complex (q : ℚ) (n : ℕ) :
    (axisA q n : ℂ) + (axisB q n : ℂ) * Complex.I =
      (1 + (q : ℂ) * Complex.I) * Complex.I ^ n := by
  induction n with
  | zero => simp [axisA, axisB]
  | succ n ih =>
    rw [(axes_next q n).1, (axes_next q n).2, Rat.cast_neg, pow_succ, ← mul_assoc, ← ih,
      add_mul, mul_assoc _ Complex.I, Complex.I_mul_I]
    ring

/-- The two leading coefficients are nonzero for a nonzero rational angle. -/
theorem axes_ne {q : ℚ} (hq : q ≠ 0) (n : ℕ) : axisA q n ≠ 0 ∧ axisB q n ≠ 0 := by
  unfold axisA axisB
  split <;> simp [hq]

/-- Uniform real bound independent of the number of turns. -/
theorem axes_bound (q : ℚ) (n : ℕ) :
    ‖(axisA q n : ℝ)‖ ≤ 1 + ‖(q : ℝ)‖ ∧ ‖(axisB q n : ℝ)‖ ≤ 1 + ‖(q : ℝ)‖ := by
  unfold axisA axisB
  split <;> simp [norm_mul, norm_pow]


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
