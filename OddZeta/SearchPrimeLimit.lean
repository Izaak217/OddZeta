module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeHorizontal
public import OddZeta.SearchPrimeEntropy
/-! # OddZeta.SearchPrimeLimit · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- Logarithm of the original grid with the exact central binomial retained. -/
theorem Q_log {n : ℕ} (hn : 0<n) :
    log (Q n) = 4*log n - log 2 + 5*log (B n) := by
  have hb := Nat.centralBinom_pos n
  rw [Q_grid,gridSize_real,B,log_mul (by positivity) (by positivity),
    log_div (by positivity) (by norm_num),log_pow,log_pow]
  norm_num

/-- A uniform upper bound on the rounding overhead in P*. -/
theorem pstar_bound {n : ℕ} (hn : 1<n) (hl : 1 ≤ log n) :
    (Pstar n:ℝ) ≤ 32*(log n)^2 := by
  have hE : 0<E n := Nat.clog_pos (by decide) hn
  have he : (2:ℝ)^(E n).pred < n := by exact_mod_cast Nat.pow_pred_clog_lt_self 2 hn
  have h := log_lt_log (by positivity) he
  rw [log_pow,Nat.pred_eq_sub_one,Nat.cast_sub hE,Nat.cast_one] at h
  have hu : (1:ℝ) ≤ E n := by exact_mod_cast hE
  have ht : (E n:ℝ) ≤ 4*log n := by
    nlinarith only [h,hl,mul_le_mul_of_nonneg_left log_two_gt_d9.le (sub_nonneg.mpr hu)]
  rw [Pstar]
  push_cast
  nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2,ht,
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ log n)]

/-- Logarithm of the search ceiling over the rationals. -/
theorem limit_log {n : ℕ} (hn : 0<n) (N : ℕ) :
    log (limit n N:ℝ) = Pstar n * log 2 + n * log (9/7) + 4*log n - log 2 +
      log (B n) + 4*log (T n N) := by
  have hQ := Q_pos hn
  have hb : 0 < B n := Nat.centralBinom_pos n
  have ht : 0 < T n N := Nat.choose_pos (by omega)
  rw [limit]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_div (Nat.cast_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr hb.ne'),Q_log hn]
  push_cast
  ring

/-- A listed point obeys a linear upper bound, with the term in log T
kept exact. The constant includes the entire P* and grid overhead. -/
theorem list_upper :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (qmin n N:ℚ) ≤ limit n N →
      log (qmin n N) ≤ 1.649*n+4*log (T n N) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (21600:ℝ)),eventually_gt_atTop (1:ℕ)]
    with n hl hn
  intro N h
  have hn' : 0<n := by omega
  have hq : (qmin n N:ℝ) ≤ (limit n N:ℝ) := by exact_mod_cast h
  have h₁ := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (qmin_pos hn' N)) hq
  rw [limit_log hn' N] at h₁
  have h₂ := log_power (T:=3600) (by exact_mod_cast hn.le : 1≤(n:ℝ)) 2 (by norm_num; linarith)
  have h₃ := pstar_bound hn (by linarith)
  have h₄ := log_central_le n
  change log (B n) ≤ _ at h₄
  have h₅ := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 0.6932)
    (Nat.cast_nonneg (α:=ℝ) n)
  have h₆ := mul_le_mul_of_nonneg_left log_cut_upper.le (Nat.cast_nonneg (α:=ℝ) n)
  have h₇ := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 1)
    (Nat.cast_nonneg (α:=ℝ) (Pstar n))
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,log_two_gt_d9,hl,Nat.cast_nonneg (α:=ℝ) n]

/-- The strict margin for K₀ on the complete denominator list. A rational
supporting line at 9/8 replaces the calculus maximization. -/
theorem heavy_bound :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N → N < 3*n → (qmin n N:ℚ) ≤ limit n N →
      7*log (K0 n N) < 3*n := by
  filter_upwards [horizontal (show (0:ℝ)<0.001 by norm_num),list_upper,
    eventually_gt_atTop (0:ℕ)] with n h hh hn
  intro N hl _ he
  have ht := h N hl
  rw [Nat.cast_add] at ht
  linarith only [ht,hh N he,entropy_list n N,Nat.cast_nonneg (α:=ℝ) N,
    Nat.cast_pos (α:=ℝ) |>.mpr hn]

end OddZeta.Search

#lint+ docBlameThm

