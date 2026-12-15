module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeEntropy
public import OddZeta.SearchVector
/-! # OddZeta.SearchPrimeDistance · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Filter

/-- Elementary comparison with the rational exponential used by the list. -/
theorem exp_cut (n : ℕ) : exp ((n:ℝ)/4) ≤ ((9:ℝ)/7)^n := by
  apply (log_le_log_iff (exp_pos _) (by positivity)).mp
  rw [log_exp,log_pow]
  linarith only [mul_le_mul_of_nonneg_left log_cut_lower.le (Nat.cast_nonneg (α:=ℝ) n)]

/-- The general list test, with the true phase and an arbitrary correction.
The binomial factor is kept exactly, including for delayed starts. -/
theorem distance_list {n N : ℕ} {a : ℤ} (hn : 0<n)
    (hd : 1 ≤ ((T n N:ℝ)/B n)^4 * 2^Pstar n * |phase n N-a|)
    (hc : cost n N a ≤ exp ((n:ℝ)/4)) : (qmin n N:ℚ) ≤ limit n N := by
  have h : (qmin n N:ℝ) ≤ (limit n N:ℝ) := by
    calc
      _ ≤ (q n N a:ℝ) := Nat.cast_le.mpr (qmin_le hn N a)
      _ ≤ (q n N a:ℝ) * (((T n N:ℝ)/B n)^4 * 2^Pstar n * |phase n N-a|) :=
        le_mul_of_one_le_right (by positivity) hd
      _ = (cost n N a * Q n) * (((T n N:ℝ)/B n)^4 * 2^Pstar n) := by
        rw [cost_phase hn]
        ring
      _ ≤ ((((9:ℝ)/7)^n)*Q n) * (((T n N:ℝ)/B n)^4 * 2^Pstar n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc.trans (exp_cut n)) (by positivity)) (by positivity)
      _ = _ := by rw [limit]; push_cast; ring
  exact_mod_cast h

/-- Delaying a start can only increase its binomial coefficient. -/
theorem B_le_T {n N : ℕ} (hl : n≤N) : B n ≤ T n N := by
  rw [B,T,Nat.centralBinom_eq_two_mul_choose]
  exact Nat.choose_le_choose _ (by omega)

/-- A phase-only list test throughout the strip. -/
theorem distance_list_simple {n N : ℕ} {a : ℤ} (hn : 0<n) (hl : n≤N)
    (hd : 1 ≤ (2:ℝ)^Pstar n * |phase n N-a|)
    (hc : cost n N a ≤ exp ((n:ℝ)/4)) : (qmin n N:ℚ) ≤ limit n N := by
  have hb : 0 < (B n:ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have ht : 1 ≤ (T n N:ℝ)/B n := (one_le_div hb).mpr (Nat.cast_le.mpr (B_le_T hl))
  apply distance_list hn _ hc
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hd

end OddZeta.Search

#lint+ docBlameThm

