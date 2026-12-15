module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBase
public import OddZeta.Gap
public import Mathlib.Analysis.Complex.ExponentialBounds
/-! # OddZeta.SearchPrimeEntropy · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- An upper supporting line for the logarithm of the binomial, obtained
from just one term of the binomial expansion. -/
theorem entropy_line (n N : ℕ) {t : ℝ} (ht : 0<t) :
    log (T n N) ≤ (n:ℝ)*log (1+t)+N*log ((1+t)/t) := by
  have ht' : (0:ℝ) < (T n N) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h : (T n N:ℝ)*t^N ≤ (1+t)^(N+n) := by
    rw [add_pow]
    refine le_trans ?_ (single_le_sum (f:=fun i => (1:ℝ)^i*t^(N+n-i)*(N+n).choose i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega : n<N+n+1)))
    rw [one_pow,one_mul,Nat.add_sub_cancel,T,mul_comm]
  have hu := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add] at hu
  rw [log_div (by positivity) ht.ne']
  linarith only [hu]

/-- The leading exponential ceiling is above exp(n/4). -/
theorem log_cut_lower : (1:ℝ)/4 < log (9/7) := by
  have h : exp 1 < ((9:ℝ)/7)^4 := exp_one_lt_d9.trans (by norm_num)
  have h' := log_lt_log (exp_pos _) h
  rw [log_exp,log_pow] at h'
  norm_num at h'
  linarith

/-- Elementary upper estimate for the same constant. -/
theorem log_cut_upper : log ((9:ℝ)/7) < 0.252 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.252) 4)
  norm_num [sum_range_succ,Nat.factorial]

/-- Rational-tangent entropy estimate on the denominator list. -/
theorem entropy_list (n N : ℕ) :
    log (T n N) ≤ 0.754*n + 0.636*N := by
  have h₁ : log ((17:ℝ)/8)<0.754 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.754) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have h₂ : log ((17:ℝ)/9)<0.636 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.636) 7)
    norm_num [sum_range_succ,Nat.factorial]
  have ht := entropy_line n N (show (0:ℝ)<9/8 by norm_num)
  rw [show (1:ℝ)+9/8=17/8 by norm_num,show (17:ℝ)/8/(9/8)=17/9 by norm_num] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α:=ℝ) N)]

/-- The symmetric supporting line. -/
theorem entropy_near (n N : ℕ) :
    log (T n N) ≤ ((n:ℝ)+N)*0.6932 := by
  have h := entropy_line n N (show (0:ℝ)<1 by norm_num)
  rw [one_add_one_eq_two,div_one,← add_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))

/-- A supporting line well suited for the range N ≥ 2n. -/
theorem entropy_far (n N : ℕ) :
    log (T n N) ≤ 1.1*n + 0.406*N := by
  have h₁ : log (3:ℝ)<1.1 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1.1) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have h₂ : log ((3:ℝ)/2)<0.406 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.406) 5)
    norm_num [sum_range_succ,Nat.factorial]
  have ht := entropy_line n N (show (0:ℝ)<2 by norm_num)
  rw [show (1:ℝ)+2=3 by norm_num] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α:=ℝ) N)]

/-- For N ≥ 3n the supporting line has slope below 0.288. -/
theorem entropy_outer (n N : ℕ) :
    log (T n N) ≤ 1.387*n + 0.288*N := by
  have h₁ : log (4:ℝ)<1.387 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have h₂ : log ((4:ℝ)/3)<0.288 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.288) 4)
    norm_num [sum_range_succ,Nat.factorial]
  have ht := entropy_line n N (show (0:ℝ)<3 by norm_num)
  rw [show (1:ℝ)+3=4 by norm_num] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α:=ℝ) N)]

end OddZeta.Search

#lint+ docBlameThm

