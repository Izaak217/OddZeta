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
public import OddZeta.SearchPrimePhase
public import OddZeta.SearchPrimeBoxCost
/-! # OddZeta.SearchPrimeOuter · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den Filter

/-- Zero minimizes the distance to the phase after the logarithmic
window. This lower bound applies to every integer correction, using the
actual minimum reduced denominator. -/
theorem cost_lower {n N : ℕ} (hn : 0<n) (hv : |phase n N|<1/2) (a : ℤ) :
    (qmin n N:ℝ) * |zetaReal 7 - (R7 n N:ℝ)| ≤ cost n N a := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (Q_pos hn))
  rw [cost_phase hn,mul_assoc,mul_comm |zetaReal 7 - (R7 n N:ℝ)|]
  have h : |phase n N| = (Q n:ℝ) * |zetaReal 7 - (R7 n N:ℝ)| := by
    rw [phase,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← h]
  exact mul_le_mul (Nat.cast_le.mpr (qmin_le hn N a)) (late_distance hv a)
    (abs_nonneg _) (by positivity)

/-- The whole outer tail lies past the logarithmic delay. -/
theorem past_cut {n N : ℕ} (hn : 0<n) (hN : 3*n ≤ N) : n+E n < N := by
  have h : E n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  omega

/-- Uniform logarithmic cost estimate on the entire unbounded outer
region, with an arbitrarily small linear loss in M. -/
theorem outer_log {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 3*n ≤ N → ∀ a : ℤ,
      0 < cost n N a ∧
      7*((N+n:ℕ):ℝ)-11*log (T n N)-2*(n:ℝ)*log 2-ε*(N+n:ℕ) ≤ log (cost n N a) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (box_overhead (show 0<ε/4 by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop Y,late_phase,
    horizontal_lower (show 0<ε/2 by positivity)] with n hn hy hv hh
  intro N hN a
  have hp : 0<N := by omega
  have he' := true_error_pos hp n
  have hq := Nat.cast_pos (α:=ℝ) |>.mpr (qmin_pos hn N)
  have h := cost_lower hn (hv N (past_cut hn hN)) a
  refine ⟨(mul_pos hq he').trans_le h,?_⟩
  have hc := log_le_log (mul_pos hq he') h
  rw [log_mul hq.ne' he'.ne'] at hc
  have hb : log (B n) ≤ 2*(n:ℝ)*log 2 := log_central_le n
  linarith only [hc,hh N (by omega),error_lower hn hp,hY (N+n) (by omega),
    hb,log_le_self (by norm_num : (0:ℝ)≤60),log_two_gt_d9]

/-- Every integer correction is too expensive when N is at least 3n.
A supporting line at N/n = 3 replaces differentiation on the half-line. -/
theorem outer_cost :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 3*n ≤ N → ∀ a : ℤ,
      exp ((n:ℝ)/4) < cost n N a := by
  filter_upwards [outer_log (by norm_num : (0:ℝ)<0.1),
    eventually_gt_atTop (0:ℕ)] with n h hn
  intro N hN a
  obtain ⟨hc,hl⟩ := h N hN a
  apply (log_lt_log_iff (exp_pos _) hc).mp
  rw [log_exp]
  rw [Nat.cast_add] at hl
  have hN' : 3*(n:ℝ)≤N := by exact_mod_cast hN
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  linarith only [hl,hN',hn',entropy_outer n N,mul_le_mul_of_nonneg_left
    log_two_lt_d9.le hn'.le]

end OddZeta.Search

#lint+ docBlameThm

