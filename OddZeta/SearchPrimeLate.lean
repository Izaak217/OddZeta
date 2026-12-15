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
/-! # OddZeta.SearchPrimeLate · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Filter

/-- In the strip the binary auxiliary exponent dominates the complete
logarithmic loss of the lower horizontal phase estimate. -/
theorem pstar_lower {n N : ℕ} (hn : 0<n) (hl : 16 ≤ log n) (hu : N<3*n) :
    8*log (N+n:ℕ) + log 60 ≤ (Pstar n:ℝ)*log 2 := by
  have hM := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (show 0<N+n by omega))
    (show ((N+n:ℕ):ℝ) ≤ 4*n by exact_mod_cast (show N+n ≤ 4*n by omega))
  rw [log_mul (by norm_num) (by positivity)] at hM
  have hE := E_lower hn
  have hE' : (16:ℝ) ≤ E n := by
    linarith only [hl,hE,mul_le_mul_of_nonneg_left
      (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) (E n))]
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (E n))
    (show 0 ≤ log 2 by linarith [log_two_gt_d9])
  rw [show (Pstar n:ℝ) = (E n:ℝ)^2 + 4*E n by simp only [Pstar,Nat.cast_add,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]]
  linarith only [hM,hE,hl,hp,mul_le_mul_of_nonneg_right hE' hp,
    log_le_self (by norm_num : (0:ℝ)≤4),log_le_self (by norm_num : (0:ℝ)≤60)]

/-- Every integer is separated from the late phase by the required
reciprocal binomial and binary factors. -/
theorem late_gap :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n+E n < N → N<3*n → ∀ a : ℤ,
      1 ≤ ((T n N:ℝ)/B n)^4 * 2^Pstar n * |phase n N-a| := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 16),eventually_gt_atTop (0:ℕ),
    late_phase] with n hl hn hv
  intro N hN hu a
  have hp : 0<N := by omega
  have hT : 0<T n N := Nat.choose_pos (by omega)
  have hB : 0<B n := Nat.centralBinom_pos n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (late_distance (hv N hN) a) (by positivity))
  have hv' := true_phase_pos hn hp
  apply (log_le_log_iff (by norm_num) (by positivity)).mp
  rw [log_one,log_mul (by positivity) hv'.ne',
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  linarith only [(horizontal_phase hn hp).1,pstar_lower hn hl hu]

/-- All low-cost corrections past the binary cutoff and before 3n occur
on the exact denominator list. No phase exceptions are needed here. -/
theorem late_list :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n+E n < N → N<3*n → ∀ a : ℤ,
      cost n N a ≤ exp ((n:ℝ)/4) → (qmin n N:ℚ) ≤ limit n N := by
  filter_upwards [late_gap,eventually_gt_atTop (0:ℕ)] with n h hn
  exact fun N hN hu a => distance_list hn (h N hN hu a)

end OddZeta.Search

#lint+ docBlameThm

