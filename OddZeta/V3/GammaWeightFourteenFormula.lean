module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFourteenRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A closed Gamma identity for the composite-level counterexample · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Fourteen


open Real

/-- Positive-argument reflection with the sine kept on the left. -/
theorem reflect {s : ℝ} (hp : 0 < s) (hl : s < 1) :
    Real.Gamma s * Real.Gamma (1-s) * sin (π*s) = π := by
  have h := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp) (mul_lt_of_lt_one_right pi_pos hl)
  rw [Gamma_mul_Gamma_one_sub,div_mul_cancel₀ _ h.ne']

/-- Duplication and reflection give the exact numerical dependence,
including the real positive square root and the two algebraic sine factors. -/
theorem identity :
    Real.Gamma (1/14) * √π * sin (π*(1/7)) =
      Real.Gamma (3/14) * Real.Gamma (5/14) * sin (π*(3/7)) := by
  have h1 : Real.Gamma (1/14) * Real.Gamma (4/7) =
      Real.Gamma (1/7) * (2:ℝ) ^ (6/7:ℝ) * √π := by
    convert Gamma_mul_Gamma_add_half (1/14) using 2 <;> norm_num
  have h3 : Real.Gamma (3/14) * Real.Gamma (5/7) =
      Real.Gamma (3/7) * (2:ℝ) ^ (4/7:ℝ) * √π := by
    convert Gamma_mul_Gamma_add_half (3/14) using 2 <;> norm_num
  have h5 : Real.Gamma (5/14) * Real.Gamma (6/7) =
      Real.Gamma (5/7) * (2:ℝ) ^ (2/7:ℝ) * √π := by
    convert Gamma_mul_Gamma_add_half (5/14) using 2 <;> norm_num
  have r1 := reflect (s := 1/7) (by norm_num) (by norm_num)
  have r3 := reflect (s := 3/7) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/7 = 6/7 by norm_num] at r1
  rw [show (1:ℝ)-3/7 = 4/7 by norm_num] at r3
  have hp : (2:ℝ) ^ (6/7:ℝ) = 2 ^ (4/7:ℝ) * 2 ^ (2/7:ℝ) := by
    rw [← rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  let c := Real.Gamma (4/7) * Real.Gamma (5/7) * Real.Gamma (6/7)
  have hc : c ≠ 0 := by
    unfold c
    apply ne_of_gt
    exact mul_pos (mul_pos (Gamma_pos_of_pos (by norm_num))
      (Gamma_pos_of_pos (by norm_num))) (Gamma_pos_of_pos (by norm_num))
  apply mul_right_cancel₀ hc
  calc
    _ = (Real.Gamma (1/14) * Real.Gamma (4/7)) * Real.Gamma (6/7) *
        sin (π*(1/7)) * Real.Gamma (5/7) * √π := by unfold c; ring
    _ = (Real.Gamma (1/7) * Real.Gamma (6/7) * sin (π*(1/7))) * Real.Gamma (5/7) *
        (2:ℝ) ^ (6/7:ℝ) * √π ^ 2 := by rw [h1]; ring
    _ = (Real.Gamma (3/7) * Real.Gamma (4/7) * sin (π*(3/7))) * Real.Gamma (5/7) *
        ((2:ℝ) ^ (4/7:ℝ) * 2 ^ (2/7:ℝ)) * √π ^ 2 := by rw [r1,r3,hp]
    _ = (Real.Gamma (3/14) * Real.Gamma (5/7)) * (Real.Gamma (5/14) * Real.Gamma (6/7)) *
        Real.Gamma (4/7) * sin (π*(3/7)) := by rw [h3,h5]; ring
    _ = _ := by unfold c; ring

end Fourteen


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
