module

import Batteries.Tactic.Lint
public import OddZeta.SearchGrid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchVector · v0.3.1

Reduction of actual small-error solutions to the short-vector problem.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- The unscaled cost, expressed through the distance to the integer. -/
theorem cost_phase {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℤ) :
    cost n N a * Q n = q n N a * |phase n N - a| := by
  have hq : 0 < (Q n:ℝ) := by exact_mod_cast Q_pos hn
  rw [cost, mul_assoc]
  congr 1
  push_cast
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, phase]
  congr 1
  field_simp
  ring

/-- The multiplier on the residual modulus is exactly the one controlling cost. -/
theorem cost_U {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℤ) :
    cost n N a * U n N = (H n N:ℝ) * multiplier n N a * |phase n N - a| := by
  have hq : 0 < (Q n:ℝ) := by exact_mod_cast Q_pos hn
  have he := cost_phase hn N a
  rw [q_multiple hn, Nat.cast_mul] at he
  have he' : (qmin n N:ℝ) * U n N = H n N * (Q n:ℝ) := by exact_mod_cast qmin_mul n N
  apply mul_right_cancel₀ hq.ne'
  linear_combination (U n N:ℝ)*he + (multiplier n N a:ℝ) * |phase n N - a| * he'

/-- Exact congruence of the true short vector, before applying Euclid. -/
theorem multiplier_dvd {n : ℕ} (hn : 0 < n) (N : ℕ) (a m : ℤ) :
    (U n N:ℤ) ∣ multiplier n N a * (-beta n N-m) - multiplier n N a * (a-m) := by
  have hc : IsCoprime (U n N:ℤ) (H n N:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact U_coprime hn N
  have hd : (cancelPart n N a:ℤ) ∣ A n N + a * H n N :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have he : (U n N:ℤ) ∣ (A n N + a * H n N) * (multiplier n N a:ℤ) := by
    have ht := mul_dvd_mul_right hd (multiplier n N a:ℤ)
    rwa [← Nat.cast_mul, cancel_mul] at ht
  apply hc.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_right (beta_spec hn N) (multiplier n N a:ℤ)) he using 1
  ring

/-- The residual congruence vector lies strictly inside the half-square-root box. -/
theorem vector_short {n N : ℕ} (hn : 0 < n) {a m : ℤ} (hm : |phase n N - m| ≤ 3/4)
    (ha : a ≠ m) (hcost : cost n N a < (H n N:ℝ) / (8 * Real.sqrt (U n N))) :
    4 * (multiplier n N a:ℤ)^2 < U n N ∧
      4 * ((multiplier n N a:ℤ) * (a-m))^2 < U n N := by
  have hU : 0 < (U n N:ℝ) := by exact_mod_cast U_pos hn N
  have hH : 0 < (H n N:ℝ) := by exact_mod_cast H_pos n N
  have ht : 0 < (multiplier n N a:ℝ) := by exact_mod_cast multiplier_pos hn N a
  have hs := Real.sqrt_pos.2 hU
  have hb : 8 * (multiplier n N a:ℝ) * |phase n N - a| < Real.sqrt (U n N) := by
    apply (mul_lt_mul_iff_right₀ hH).mp
    have hc := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hcost) hs
    have he : cost n N a * (8 * Real.sqrt (U n N)) * Real.sqrt (U n N) =
        8 * ((H n N:ℝ) * multiplier n N a * |phase n N - a|) := by
      rw [← cost_U hn, mul_assoc, mul_assoc 8, ← sq, Real.sq_sqrt hU.le]
      ring
    rw [he] at hc
    linarith only [hc]
  have h1 : (1:ℝ) ≤ |(a:ℝ) - m| := by
    have hi : (1:ℤ) ≤ |a - m| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr ha)
      omega
    exact_mod_cast hi
  have hb' : |(a:ℝ) - m| ≤ 4 * |phase n N - a| := by
    have htri := abs_sub_le (a:ℝ) (phase n N) m
    rw [abs_sub_comm (a:ℝ) (phase n N)] at htri
    linarith only [htri, h1, hm]
  have hz : 2 * (multiplier n N a:ℝ) * |(a:ℝ) - m| < Real.sqrt (U n N) := by
    linarith only [mul_le_mul_of_nonneg_left hb' ht.le, hb]
  have hm' := (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (multiplier n N a:ℝ)) h1).trans_lt hz
  have hzn := pow_lt_pow_left₀ hz (by positivity) (by decide : 2 ≠ 0)
  have htn := pow_lt_pow_left₀ hm' (by positivity) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt hU.le, mul_pow, sq_abs, ← mul_pow] at hzn
  rw [Real.sq_sqrt hU.le] at htn
  have ht' : 4 * (multiplier n N a:ℝ)^2 < U n N := by linarith only [htn]
  have hz' : 4 * ((multiplier n N a:ℝ) * (a-m))^2 < U n N := by linarith only [hzn]
  exact_mod_cast And.intro ht' hz'

end OddZeta.Search

#lint+ docBlameThm
