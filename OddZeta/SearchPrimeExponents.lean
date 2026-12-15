module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeDecay
/-! # OddZeta.SearchPrimeExponents · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- The function f in the Appendix A entropy estimates. -/
noncomputable def horizontalEntropy (x : ℝ) := (x+1)*log (x+1)-x*log x

/-- The normalized no-carry weight u in the appendix. -/
noncomputable def horizontalRate (x : ℝ) := x+1-horizontalEntropy x

/-- Exact identification of n f(N/n) with the binomial entropy. -/
theorem horizontal_entropy_eq {n N : ℕ} (hn : 0<n) (hN : 0<N) :
    n*horizontalEntropy (N/(n:ℝ)) = ((N+n:ℕ):ℝ)*binEntropy (Entropy.fraction N n) := by
  rw [horizontalEntropy,Entropy.entropy_formula hN hn,Nat.cast_add,
    show (N:ℝ)/n + 1 = (N+n:ℝ)/n by field_simp,
    log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  field_simp
  ring

/-- The binomial error is at most one explicit logarithm on the
unbounded horizontal range. -/
theorem horizontal_binomial {n N : ℕ} (hn : 0<n) (hN : 0<N) :
    log (T n N) ≤ n*horizontalEntropy (N/(n:ℝ)) ∧
      n*horizontalEntropy (N/(n:ℝ)) ≤ log (T n N) + log (N+n+1:ℕ) := by
  rw [horizontal_entropy_eq hn hN]
  exact Entropy.entropy_bounds hN hn

/-- An exact supporting line for f at an arbitrary positive argument. -/
theorem horizontal_support {x t : ℝ} (hx : 0<x) (ht : 0<t) :
    horizontalEntropy x ≤ log (1+t) + x*log ((1+t)/t) := by
  have h₁ := log_le_sub_one_of_pos (show 0<(x+1)/(1+t) by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0<((x+1)/x)/((1+t)/t) by positivity)
  rw [log_div (by positivity) (by positivity)] at h₁
  rw [log_div (by positivity) (by positivity),log_div (by positivity) hx.ne'] at h₂
  have h₃ : (x+1)/(1+t)-1 + x*(((x+1)/x)/((1+t)/t)-1)=0 := by
    field_simp
    ring
  rw [horizontalEntropy]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hx.le,h₃]

/-- The exact leading expression for the heavy-prime budget is uniformly
below three. The supporting line at 9/8 suffices without maximizing f. -/
theorem heavy_rate {x : ℝ} (hx : 0<x) :
    log (36/7) + 11*horizontalEntropy x - 7*(1+x) < 2.94 := by
  have h₁ : log ((17:ℝ)/8)<0.754 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.754) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have h₂ : log ((17:ℝ)/9)<0.636 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.636) 7)
    norm_num [sum_range_succ,Nat.factorial]
  have ht := horizontal_support hx (by norm_num : (0:ℝ)<9/8)
  rw [show (1:ℝ)+9/8=17/8 by norm_num,show (17:ℝ)/8/(9/8)=17/9 by norm_num] at ht
  rw [show (36:ℝ)/7 = (9/7)*2^2 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat]
  linarith only [ht,h₁,mul_lt_mul_of_pos_left h₂ hx,hx,log_cut_upper,log_two_lt_d9]

end OddZeta.Search

#lint+ docBlameThm

