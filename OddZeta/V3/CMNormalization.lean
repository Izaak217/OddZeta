module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two beta periods in Gamma coordinates · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM

open Real

/-- Normalized half-beta integral on a positive sheet. -/
def halfBeta (t : ℝ) : ℝ := Gamma t * √π / Gamma (t + 1/2)

/-- Identification with the analytic integral in the comparison. -/
theorem halfBeta_value (t : ℝ) (ht : 0 < t) :
    Complex.betaIntegral (t : ℂ) (1/2) = (halfBeta t : ℂ) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have he : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [he,Complex.betaIntegral_eq_Gamma_mul_div _ _ ht hh,← Complex.ofReal_add,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
    Gamma_one_half_eq,halfBeta,Complex.ofReal_div,Complex.ofReal_mul]

/-- Quartic normalization. -/
theorem fourth :
    halfBeta (1/4) / 2 = Gamma (1/4)^2 * √2 / (4 * √π) := by
  have h := Gamma_mul_Gamma_one_sub (1/4)
  rw [show 1-(1/4:ℝ) = 1/4 + 1/2 by norm_num,← mul_div_assoc,mul_one,sin_pi_div_four] at h
  have ha := Gamma_pos_of_pos (show 0 < (1/4:ℝ) by norm_num)
  have hc : Gamma (1/4+1/2) = π / (√2/2) / Gamma (1/4) := (eq_div_iff ha.ne').mpr
    (by rw [mul_comm]; exact h)
  unfold halfBeta
  rw [hc]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- Cubic normalization, with the positive real cube root. -/
theorem third :
    halfBeta (1/3) / 3 = Gamma (1/3)^3 * √3 / (6 * 2^(1/3:ℝ) * π) := by
  have h := Gamma_mul_Gamma_one_sub (1/3)
  rw [show 1-(1/3:ℝ) = 2*(1/3) by norm_num,← mul_div_assoc π,mul_one,sin_pi_div_three] at h
  have ha := Gamma_pos_of_pos (show 0 < (1/3:ℝ) by norm_num)
  have hc : Gamma (2*(1/3)) = π / (√3/2) / Gamma (1/3) := (eq_div_iff ha.ne').mpr
    (by rw [mul_comm]; exact h)
  have hd := Gamma_mul_Gamma_add_half (1/3)
  rw [hc,show 1-2*(1/3:ℝ) = 1/3 by norm_num] at hd
  unfold halfBeta
  rw [show Gamma (1/3+1/2) = _ from (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans hd)]
  field_simp
  norm_num


end OddZeta.V3.CM

#lint+ docBlameThm
