module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMNormalization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rational powers for the CM exchange · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM

open Real

/-- Clearing the square root of pi without adjoining a root to the old field. -/
theorem fourth_power :
    Gamma (1/4)^4 = 8 * π * (halfBeta (1/4) / 2)^2 := by
  rw [fourth,div_pow,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    sq_sqrt pi_pos.le]
  field_simp
  ring

/-- Clearing both radicals on the cubic curve. -/
theorem third_power :
    Gamma (1/3)^18 = 6912 * π^6 * (halfBeta (1/3) / 3)^6 := by
  have ht : ((2:ℝ)^(1/3:ℝ))^3 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hc : (√3 : ℝ)^6 = 27 := by
    rw [show 6 = 2*3 by rfl,pow_mul,sq_sqrt (by norm_num)]
    norm_num
  have hr : ((2:ℝ)^(1/3:ℝ))^6 = 4 := by
    rw [show 6 = 3*2 by rfl,pow_mul,ht]
    norm_num
  rw [third,div_pow,mul_pow,mul_pow,mul_pow,hc,hr]
  field_simp
  ring

end OddZeta.V3.CM

#lint+ docBlameThm
