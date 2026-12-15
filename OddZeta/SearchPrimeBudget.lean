module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeExponents
/-! # OddZeta.SearchPrimeBudget · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- The complete nonexponential ceiling overhead, including P*, is
smaller than any prescribed linear fraction. -/
theorem list_overhead {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (Pstar n:ℝ)*log 2 + 4*log n - log 2 ≤ ε*n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (216/ε)),
    ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop (1:ℕ)] with n h hl hn
  have h₁ := log_power (T:=36/ε) (by exact_mod_cast hn.le : 1 ≤ (n:ℝ)) 2
    (by norm_num; convert h using 1; ring)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 1)
    (Nat.cast_nonneg (α:=ℝ) (Pstar n))
  have h₃ := mul_le_mul_of_nonneg_left hl (show 0≤log n by linarith only [hl])
  linarith only [h₁,h₂,h₃,pstar_bound hn hl,log_two_gt_d9]

/-- Upper bound for the original grid on the logarithmic scale. -/
theorem Q_upper {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, log (Q n) ≤ 10*(n:ℝ)*log 2 + ε*n := by
  filter_upwards [list_overhead he,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [Q_log hn]
  have hb : log (B n) ≤ 2*(n:ℝ)*log 2 := log_central_le n
  linarith only [h,hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pstar n))
    (show 0≤log 2 by linarith [log_two_gt_d9])]

/-- The full Appendix A estimate for K₀, with the entropy at the actual
ratio N/n and an arbitrary positive error on the order scale. -/
theorem heavy_exponent {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n → (qmin n N:ℚ) ≤ limit n N →
      7*log (K0 n N) ≤ n*(log (36/7) + 11*horizontalEntropy (N/(n:ℝ)) -
        7*(1+N/(n:ℝ)) + ε) := by
  filter_upwards [horizontal (show 0<ε/8 by positivity),
    list_overhead (show 0<ε/2 by positivity),eventually_gt_atTop (0:ℕ)] with n h ho hn
  intro N hl hu hq
  have ht := h N hl
  rw [Nat.cast_add] at ht
  have hq' : (qmin n N:ℝ) ≤ (limit n N:ℝ) := by exact_mod_cast hq
  have h₁ := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (qmin_pos hn N)) hq'
  rw [limit_log hn N] at h₁
  have h₂ : log (B n) ≤ 2*(n:ℝ)*log 2 := log_central_le n
  have h₃ : (n:ℝ)*(1+N/(n:ℝ))=N+n := by field_simp; ring
  have h₄ := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ 3*n by exact_mod_cast hu.le) he.le
  rw [show (36:ℝ)/7=(9/7)*2^2 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat]
  linarith only [ht,ho,h₁,h₂,h₃,h₄,(horizontal_binomial hn (hn.trans_le hl)).1]

end OddZeta.Search

#lint+ docBlameThm

