module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowShiftLimit
/-! # OddZeta.SingleRowGridLimit · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter
open scoped Topology

/-- The central order step on the grid after all A start steps.
At the final start the binomial quotient is exactly A+1. -/
theorem grid_final_step (A j : ℕ) :
    (j+1) * base (j+1) (A*(j+1)) =
      (4*j+2) * (A+1)^4 * base j (A*j+A) := by
  have he : (j+1+A*(j+1)).choose (j+1) = (A+1) * (j+(A*j+A)).choose j := by
    rw [show j+1+A*(j+1)=(A+1)*(j+1) by ring,
      Nat.choose_mul_right (by omega : j+1≠0),Nat.add_sub_cancel,
      show (A+1)*(j+1)-1=j+(A*j+A) by rw [Nat.mul_succ,Nat.succ_mul]; omega]
  rw [base,base,he,← two_mul,← two_mul,← Nat.centralBinom_eq_two_mul_choose,
    ← Nat.centralBinom_eq_two_mul_choose,← mul_assoc (j+1),Nat.succ_mul_centralBinom_succ]
  ring

/-- An exact ratio identity reducing all factorial quotients to U. -/
theorem grid_next {A j : ℕ} (hA : 0<A) (hj : 0<j) :
    grid A (j+1)/grid A j = (4 - 2/((j:ℝ)+1)) * (A+1:ℝ)^4 /
      (shiftProduct A j A:ℝ) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (grid_final_step A j)
  have hv := congrArg (Rat.cast : ℚ → ℝ) (shiftProduct_base A j A)
  simp only [Rat.cast_mul,Rat.cast_natCast] at hv
  rw [Nat.cast_mul (j+1),Nat.cast_add j,Nat.cast_one,Nat.cast_mul (_ * _)
      (base j _),Nat.cast_mul (4*j+2),Nat.cast_pow,Nat.cast_add A,Nat.cast_one,
      Nat.cast_add (4*j),Nat.cast_mul 4,Nat.cast_ofNat,Nat.cast_ofNat] at he
  have hb := base_pos j (Nat.mul_pos hA hj)
  have hu := shift_pos hA hj A
  rw [grid,grid]
  field_simp
  rw [← hv]
  linear_combination (shiftProduct A j A:ℝ) * he

/-- The factorial quotient constant is the exponential of four
times the ordinary binomial entropy. -/
theorem grid_step_rate {A : ℕ} (hA : 0<A) :
    (A+1:ℝ)^4 / decay A ^ A = exp (4 * Witness.binRate (A+1)) := by
  have hd := decay_pos hA
  have he : ((A+1:ℕ):ℝ)-1 = A := by simp
  refine (exp_log (by positivity : 0 < (A+1:ℝ)^4 / decay A ^ A)).symm.trans ?_
  congr 1
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,decay,log_pow,
    log_div (by positivity) (by positivity),Witness.binRate,he,Nat.cast_add A,
    Nat.cast_one,Nat.cast_ofNat]
  ring

/-- The neighboring grid ratio from the short-difference proof. -/
theorem grid_next_limit {A : ℕ} (hA : 0<A) :
    Tendsto (fun j : ℕ => grid A (j+1)/grid A j) atTop
      (𝓝 (4 * exp (4 * Witness.binRate (A+1)))) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun j : ℕ => (2:ℝ)/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h₂ := ((h₁.const_sub 4).mul_const ((A+1:ℝ)^4)).div
    (fixed_shift_limit hA A) (pow_ne_zero _ (decay_pos hA).ne')
  rw [sub_zero,mul_div_assoc,grid_step_rate hA] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  exact (grid_next hA hj).symm

/-- The ratio limit is strictly greater than one. -/
theorem grid_next_gt {A : ℕ} (hA : 0<A) :
    1 < 4 * exp (4 * Witness.binRate (A+1)) := by
  have h := (Witness.bin_finite (show 2≤A+1 by omega) (Nat.succ_pos 0)).1
  have hb := Nat.choose_pos (show 1≤(A+1)*1 by omega)
  have hh := (log_nonneg (Nat.one_le_cast.mpr hb)).trans h
  norm_num only [Nat.cast_one,mul_one] at hh
  have he : 1 ≤ exp (4*Witness.binRate (A+1)) := one_le_exp_iff.mpr (by positivity)
  linarith

end OddZeta.SingleRow

#lint+ docBlameThm

