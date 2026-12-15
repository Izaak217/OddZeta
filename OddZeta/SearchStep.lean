module

import Batteries.Tactic.Lint
public import OddZeta.SearchPath
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchStep · v0.3.1

The constant and first-order contributions of one step and their exact simultaneous clearing.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- Constant coefficient of a product, using coefficient notation throughout. -/
theorem product_zero (P S : ℚ⟦X⟧) : coeff 0 (P*S) = coeff 0 P * coeff 0 S := by
  rw [coeff_zero_eq_constantCoeff, map_mul]

/-- First coefficient of a product, using the same notation for constants. -/
theorem product_one (P S : ℚ⟦X⟧) :
    coeff 1 (P*S) = coeff 1 P * coeff 0 S + coeff 0 P * coeff 1 S := by
  rw [coeff_one_mul, coeff_zero_eq_constantCoeff, mul_comm (coeff 1 S)]

/-- Both coefficients at a start step. -/
theorem linear_pair (j u : ℕ) :
    coeff 0 (step j u false) = 2*(u:ℚ)+j ∧ coeff 1 (step j u false) = -2 := by
  have h : step j u false = C (2*(u:ℚ)+j) - C 2 * X := by
    simp only [step, Bool.false_eq_true, not_false_eq_true, ite_eq_right, D,
      map_add, map_mul, map_ofNat, map_natCast]
    ring
  rw [h]
  simp only [map_sub, coeff_C_mul, coeff_C]
  norm_num

/-- Both coefficients at an order step. -/
theorem quadratic_pair (j u : ℕ) :
    coeff 0 (step j u true) = cert ((j+1:ℕ):ℚ) (u:ℚ) / ((4*j+2:ℕ):ℚ) ∧
    coeff 1 (step j u true) = -(4*(u:ℚ)+6*((j+1:ℕ):ℚ)-4) / ((4*j+2:ℕ):ℚ) := by
  have hh : coeff 1 (X^2:ℚ⟦X⟧) = 0 := by
    rw [sq, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff, constantCoeff_X]
  rw [step, ite_eq_left rfl, quadratic_eq, coeff_C_mul, coeff_C_mul]
  simp only [map_add, map_sub, coeff_C_mul, coeff_C, hh,
    coeff_zero_eq_constantCoeff, map_pow, constantCoeff_X, zero_pow (by decide : 2 ≠ 0)]
  norm_num
  constructor <;> rw [div_eq_mul_inv] <;> ring

namespace Box

/-- A forward step lies wholly inside the rectangle. -/
def Legal (b : Box) (j u : ℕ) (order : Bool) : Prop :=
  b.Inside j u ∧ (if order then j < b.hi else u < b.right)

/-- Every start step of the prescribed path is legal. -/
theorem legal_start {b : Box} {n N i : ℕ} (h : b.Inside n N)
    (hi : i ∈ range (N-b.left)) : b.Legal b.lo (b.left+i) false := by
  simp only [Legal, Bool.false_eq_true, not_false_eq_true, ite_eq_right, Inside]
  unfold Inside at h
  have := mem_range.mp hi
  omega

/-- Every order step of the prescribed path is legal. -/
theorem legal_order {b : Box} {n N i : ℕ} (h : b.Inside n N)
    (hi : i ∈ range (n-b.lo)) : b.Legal (b.lo+i) N true := by
  change b.Inside (b.lo+i) N ∧ b.lo+i < b.hi
  unfold Inside
  unfold Inside at h
  have := mem_range.mp hi
  omega

/-- The denominator of every multiplier and derivative divides twice the lcm. -/
theorem step_clear {b : Box} {j u : ℕ} {o : Bool} (h : b.Legal j u o) :
    (2*(b.common:ℚ)) * coeff 0 (step j u o) ∈ whole ∧
      (2*(b.common:ℚ)) * coeff 1 (step j u o) ∈ whole := by
  cases o with
  | false =>
    rw [(linear_pair j u).1, (linear_pair j u).2]
    have hh := whole.mul_mem whole_two (whole_nat b.common)
    exact ⟨whole.mul_mem hh (whole.add_mem (whole.mul_mem whole_two (whole_nat u))
      (whole_nat j)), whole.mul_mem hh (whole.neg_mem whole_two)⟩
  | true =>
    have hd : 4*j+2 ∣ 2*b.common := by
      rw [show 4*j+2 = 2*(2*j+1) by omega]
      have hi : j < b.hi := h.2
      have hl := h.1.1
      exact Nat.mul_dvd_mul_left 2 (double_dvd (by omega) (by omega))
    have hh := quotient_whole (by omega : 4*j+2 ≠ 0) hd
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    rw [(quadratic_pair j u).1, (quadratic_pair j u).2]
    have h4 : (4:ℚ) ∈ whole := by simp
    have h5 : (5:ℚ) ∈ whole := by simp
    have h6 : (6:ℚ) ∈ whole := by simp
    have hq := whole_nat (j+1)
    have hu := whole_nat u
    constructor
    · rw [← mul_div_assoc, mul_div_right_comm]
      apply whole.mul_mem hh
      exact whole.add_mem (whole.add_mem (whole.mul_mem whole_two (whole.pow_mem hu _))
        (whole.mul_mem (whole.sub_mem (whole.mul_mem h6 hq) h4) hu))
        (whole.add_mem (whole.sub_mem (whole.mul_mem h5 (whole.pow_mem hq _))
          (whole.mul_mem h6 hq)) whole_two)
    · rw [← mul_div_assoc, mul_div_right_comm]
      exact whole.mul_mem hh (whole.neg_mem (whole.sub_mem (whole.add_mem (whole.mul_mem h4 hu)
        (whole.mul_mem h6 hq)) h4))

end Box

end OddZeta.Search

#lint+ docBlameThm
