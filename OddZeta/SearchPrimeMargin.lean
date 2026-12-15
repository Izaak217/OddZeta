module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeApprox
/-! # OddZeta.SearchPrimeMargin · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- Explicit comparison in the three ranges of N/n. The supporting lines
have rational coefficients so the strict margin is a linear calculation. -/
theorem margin_arithmetic {n N : ℕ} (hn : 8≤n) (hl : n≤N) (hu : N<3*n)
    (hr : Room n N) (ha : Accurate n)
    (hs : ((N+n:ℕ):ℝ) - log (T n N) - 0.0001*(N+n:ℕ) ≤ mass (persistent n N))
    (hq : log (Q n)/2 + log 8 ≤ 5*n*log 2+0.003*n) :
    (n:ℝ)/4 + log 8 < log ((H n N:ℝ)/√(U n N:ℝ)) := by
  obtain ⟨h₁,h₂,h₃⟩ := loss_cases hn hl hr ha
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hl' : (n:ℝ)≤N := Nat.cast_le.mpr hl
  have hu' : (N:ℝ)<3*n := by exact_mod_cast hu
  have ht := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 0.6932) hn'.le
  have he := HU_finite (by omega) hl hr
  rw [Nat.cast_add] at hs
  rcases le_or_gt (2*N) (3*n) with h | h
  · linarith only [hn',hl',hu',ht,he,hs,hq,h₁ h,entropy_near n N]
  have h' : 3*(n:ℝ)<2*N := by exact_mod_cast h
  rcases le_or_gt N (2*n) with h | h
  · linarith only [hn',h',hu',ht,he,hs,hq,h₂ h,entropy_near n N]
  have h'' : 2*(n:ℝ)<N := by exact_mod_cast h
  linarith only [hn',h'',hu',ht,he,hs,hq,h₃,entropy_far n N]

/-- Uniform height margin of Appendix A, with the original reduced
scaled denominator H and maximal prime-to-H part U. -/
theorem height_margin :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      exp ((n:ℝ)/4) < (H n N:ℝ)/(8*√(U n N:ℝ)) := by
  filter_upwards [eventually_ge_atTop (8:ℕ),eventually_room,eventually_accurate,
    persistent_lower (show (0:ℝ)<0.0001 by norm_num),grid_overhead] with n hn hr ha hs hq
  intro N hl hu
  have h := margin_arithmetic hn hl hu (hr N) ha (hs N hl) hq
  have hh := H_pos n N
  have hv := U_pos (by omega : 0<n) N
  rw [log_div (by positivity) (by positivity)] at h
  rw [← log_lt_log_iff (exp_pos _) (by positivity),log_exp,
    log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity)]
  linarith only [h]

end OddZeta.Search

#lint+ docBlameThm

