module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerBasic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerGeometric · v3.0.0

The finite divided difference and its two derivatives give the
coefficients of the mixed numerator without a power-series expansion.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


open Finset

/-- A divided difference without division, evaluated also at (0,0). -/
def geo (q : ℕ) (z w : ℂ) : ℂ :=
  ∑ i ∈ range q, z^i*w^(q-1-i)

/-- First partial of the divided difference. -/
def left (q : ℕ) (z w : ℂ) : ℂ :=
  ∑ i ∈ range (q-1), ((i:ℂ)+1)*z^i*w^(q-2-i)

/-- Second partial of the divided difference. -/
def right (q : ℕ) (z w : ℂ) : ℂ :=
  ∑ i ∈ range (q-1), ((q:ℂ)-1-i)*z^i*w^(q-2-i)

/-- The cancellation is exact before dividing. -/
theorem geo_eq (q : ℕ) (z w : ℂ) :
    (w-z)*geo q z w = w^q-z^q :=
  (Commute.all z w).mul_neg_geom_sum₂ q

/-- Termwise differentiation with the first zero term removed. -/
theorem left_deriv (q : ℕ) (z w : ℂ) :
    HasDerivAt (fun x => geo q x w) (left q z w) z := by
  have h : HasDerivAt (fun x => geo q x w)
      (∑ i ∈ range q, (i:ℂ)*z^(i-1)*w^(q-1-i)) z := by
    unfold geo
    apply HasDerivAt.fun_sum
    intro i _
    simpa using! ((hasDerivAt_id' z).pow i).mul_const (w^(q-1-i))
  cases q with
  | zero => simpa [left] using h
  | succ n =>
    rw [sum_range_succ'] at h
    simp only [Nat.add_sub_cancel,Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one] at h
    convert h using 1
    unfold left
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i _
    rw [show n+1-2-i = n-(i+1) by omega]

/-- Termwise differentiation with the last zero term removed. -/
theorem right_deriv (q : ℕ) (z w : ℂ) :
    HasDerivAt (geo q z) (right q z w) w := by
  have h : HasDerivAt (geo q z)
      (∑ i ∈ range q, z^i*((↑(q-1-i):ℂ)*w^(q-1-i-1))) w := by
    unfold geo
    apply HasDerivAt.fun_sum
    intro i _
    simpa using! ((hasDerivAt_id' w).pow (q-1-i)).const_mul (z^i)
  cases q with
  | zero => simpa [right] using h
  | succ n =>
    rw [sum_range_succ] at h
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,add_zero] at h
    convert h using 1
    unfold right
    simp only [Nat.add_sub_cancel,Nat.cast_succ,add_sub_cancel_right]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (mem_range.mp hi).le,
      show n+1-2-i = n-i-1 by omega]
    ring

/-- Differentiating the polynomial cancellation in the first variable. -/
theorem geo_left (q : ℕ) (z w : ℂ) :
    (w-z)*left q z w - geo q z w = -(q:ℂ)*z^(q-1) := by
  have h := (((hasDerivAt_const z w).sub (hasDerivAt_id' z)).fun_mul (left_deriv q z w))
  simp only [Pi.sub_apply,geo_eq] at h
  have he := h.unique ((hasDerivAt_const z (w^q)).sub ((hasDerivAt_id' z).pow q))
  linear_combination he

/-- Differentiating the same cancellation in the second variable. -/
theorem geo_right (q : ℕ) (z w : ℂ) :
    (w-z)*right q z w + geo q z w = (q:ℂ)*w^(q-1) := by
  have h := (((hasDerivAt_id' w).sub_const z).fun_mul (right_deriv q z w))
  simp only [geo_eq] at h
  have he := h.unique (((hasDerivAt_id' w).pow q).sub_const (z^q))
  linear_combination he

/-- Mixed numerator identity, including the two outside coefficients. -/
theorem geo_mixed (q : ℕ) (z w : ℂ) :
    (w-z)^2*((left q z w-right q z w)/2) =
      w^q-z^q - (q:ℂ)/2*(w^(q-1)+z^(q-1))*(w-z) := by
  linear_combination (w-z)/2 * geo_left q z w - (w-z)/2 * geo_right q z w + geo_eq q z w


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
