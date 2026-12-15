module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeLimit
public import OddZeta.CoefficientBounds
/-! # OddZeta.SearchPrimeDecay · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Entropy Filter

/-- The uncorrected true error is strictly positive at every positive start. -/
theorem true_error_pos {N : ℕ} (hN : 0<N) (n : ℕ) :
    0 < |zetaReal 7 - (R7 n N:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (R_ne 4 n hN).symm)

/-- A finite lower bound for the actual uncorrected error, with the
normalization constant and both binomial factors retained. -/
theorem error_lower {n N : ℕ} (hn : 0<n) (hN : 0<N) :
    -8*log (N+n:ℕ)-log 60-4*log (T n N)-log (B n)+log 2 ≤
      log |zetaReal 7-(R7 n N:ℝ)| := by
  have h := (normalized_log 4 hN hn).1
  rw [log_mul (weight_pos 4 N n).ne' (J_pos 4 n hN).ne',weight_log,
    integral_log 4 n hN,show (scale 4:ℝ)=60 by norm_num [scale],Nat.cast_ofNat] at h
  change -((4:ℝ)+4)*log (N+n:ℕ) ≤ log 60 + 4*log (T n N) +
    (log (B n)-log 2 + log |zetaReal 7-(R7 n N:ℝ)|) at h
  linarith only [h]

/-- The absolute true phase is positive. -/
theorem true_phase_pos {n N : ℕ} (hn : 0<n) (hN : 0<N) : 0 < |phase n N| := by
  rw [phase,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_pos (Nat.cast_pos.mpr (Q_pos hn)) (true_error_pos hN n)

/-- Cancellation of the exponential part of the error leaves only a
polynomial loss in the scaled phase. -/
theorem phase_lower {n N : ℕ} (hn : 0<n) (hN : 0<N) :
    -8*log (N+n:ℕ)-log 60+4*log n+4*log (B n)-4*log (T n N) ≤
      log |phase n N| := by
  rw [phase,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    log_mul (Nat.cast_ne_zero.mpr (Q_pos hn).ne') (true_error_pos hN n).ne',Q_log hn]
  linarith only [error_lower hn hN]

/-- Exact finite identity behind the horizontal phase estimate.
It retains the full polynomial normalization. -/
theorem phase_identity {n N : ℕ} (hn : 0<n) (hN : 0<N) :
    log |phase n N| + 4*log ((T n N:ℝ)/B n) =
      log (Kernel.Entropy.weight 4 N n * J 4 N n) - log 60 + 4*log n := by
  have hT : 0<T n N := Nat.choose_pos (by omega)
  have hB : 0<B n := Nat.centralBinom_pos n
  rw [phase,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    log_mul (Nat.cast_ne_zero.mpr (Q_pos hn).ne') (true_error_pos hN n).ne',Q_log hn,
    log_div (by positivity) (by positivity),
    log_mul (weight_pos 4 N n).ne' (J_pos 4 n hN).ne',weight_log,
    integral_log 4 n hN,show (scale 4:ℝ)=60 by norm_num [scale]]
  change 4*log n-log 2+5*log (B n)+log |zetaReal 7-(R7 n N:ℝ)|+
    4*(log (T n N)-log (B n)) =
    log 60 + 4*log (T n N) +
    (log (B n)-log 2 + log |zetaReal 7-(R7 n N:ℝ)|) - log 60 + 4*log n
  ring

/-- Two explicit logarithmic losses in (horizphase), uniform over all
positive n and N. -/
theorem horizontal_phase {n N : ℕ} (hn : 0<n) (hN : 0<N) :
    -8*log (N+n:ℕ)-log 60 ≤ log |phase n N| + 4*log ((T n N:ℝ)/B n) ∧
      log |phase n N| + 4*log ((T n N:ℝ)/B n) ≤
        9*log (N+n:ℕ) + log (tailConstant 4) := by
  rw [phase_identity hn hN]
  have h := normalized_log 4 hN hn
  rw [Nat.cast_ofNat] at h
  have h₁ := log_nonneg (by exact_mod_cast hn : 1≤(n:ℝ))
  have h₂ := log_le_log (Nat.cast_pos.mpr hn)
    (Nat.cast_le.mpr (show n≤N+n by omega) : (n:ℝ)≤(N+n:ℕ))
  constructor <;> linarith only [h.1,h.2,h₁,h₂,log_nonneg (by norm_num : (1:ℝ)≤60)]

end OddZeta.Search

#lint+ docBlameThm

