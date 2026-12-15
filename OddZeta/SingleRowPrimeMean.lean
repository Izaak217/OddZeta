module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCube
public import OddZeta.SingleRowLocal
import Mathlib.Tactic.LinearCombination
/-! # OddZeta.SingleRowPrimeMean · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Each prime above Y/8 contributes at most 2 log p / ∛Y. -/
theorem prime_eighth {Y : ℕ} (hy : 0 < Y) :
    (∑ p ∈ Y.primesLE \ (Y/8).primesLE, log p/cube p) ≤
      2*log 4*(cube Y)^2 := by
  have hY : 0 < cube Y := cube_pos (by positivity)
  calc
    _ ≤ ∑ p ∈ Y.primesLE \ (Y/8).primesLE, log p*(2/cube Y) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      have hpr := Nat.prime_of_mem_primesLE hp
      have hl : Y/8 < p := by
        by_contra! h
        exact hn (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
      have he : (Y:ℝ) ≤ 8*p := by exact_mod_cast (show Y ≤ 8*p by omega)
      have hP := cube_pos (Nat.cast_pos (α:=ℝ) |>.mpr hpr.pos)
      have hu : cube Y ≤ 2*cube p := by
        apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
        rw [cube_pow (by positivity),mul_pow,cube_pow (by positivity)]
        norm_num
        exact he
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hP hY).mpr
        (by simpa only [one_mul] using hu)) (log_natCast_nonneg _)
    _ ≤ log 4*Y*(2/cube Y) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (mass_mono sdiff_subset).trans ?_
      rw [mass,← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = _ := by
      rw [← mul_div_assoc,div_eq_iff hY.ne']
      linear_combination -2*log 4 * cube_pow (by positivity : (0:ℝ) ≤ Y)

/-- Elementary dyadic substitute for partial summation. The split at
one eighth gives a factor one quarter on the earlier range. -/
theorem inverse_cube_primes (Y : ℕ) :
    (∑ p ∈ Y.primesLE, log p / cube p) ≤ 4*log 4*(cube Y)^2 := by
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    rcases eq_or_ne Y 0 with rfl | hy
    · have h₀ : Nat.primesLE 0 = ∅ := by
        ext p
        simp only [Nat.mem_primesLE,notMem_empty,iff_false]
        exact fun h => h.2.ne_zero (Nat.eq_zero_of_le_zero h.1)
      rw [h₀,sum_empty]
      have := log_nonneg (by norm_num : (1:ℝ)≤4)
      positivity
    have hpos := Nat.pos_of_ne_zero hy
    have hs : (Y/8).primesLE ⊆ Y.primesLE := by
      intro p hp
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
    have he : 2*cube (Y/8:ℕ) ≤ cube Y := by
      have hc := cube_pos (Nat.cast_pos (α:=ℝ) |>.mpr hpos)
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) hc.le
      rw [mul_pow,cube_pow (by positivity),cube_pow (by positivity)]
      norm_num
      exact_mod_cast (show 8*(Y/8) ≤ Y by omega)
    have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Real.rpow_nonneg (Nat.cast_nonneg (Y/8)) ((1:ℝ)/3))) he 2
    have h4 := log_nonneg (by norm_num : (1:ℝ)≤4)
    have h2 := (add_le_add (prime_eighth hpos) (ih (Y/8) (by omega)))
    rw [sum_sdiff hs] at h2
    change (2*cube (Y/8:ℕ))^2 ≤ (cube Y)^2 at hl
    have hm := mul_le_mul_of_nonneg_left hl h4
    nlinarith only [h2,hm,mul_nonneg h4 (sq_nonneg (cube Y))]

end OddZeta.SingleRow

#lint+ docBlameThm

