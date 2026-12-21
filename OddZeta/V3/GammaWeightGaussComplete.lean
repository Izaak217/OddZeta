module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightGaussFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The classical Gauss multiplication constant and exact product · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Gauss

open Real Set


/-- The two-fold fiber at one fixes the multiplication constant. -/
theorem fiber_two : fiber 2 1 = log π / 2 := by
  simp only [fiber,sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,
    Nat.cast_two,add_zero]
  rw [Gamma_one_half_eq,show ((1:ℝ)+1)/2 = 1 by norm_num,Gamma_one,log_one,add_zero,
    log_sqrt pi_pos.le]

variable {k : ℕ} [NeZero k] {s : ℝ}

/-- Comparing refinement by k then two and by two then k gives the full
classical normalization without a sine product or a limiting choice of sign. -/
theorem constant : fiber k 1 = ((k : ℝ)-1)/2 * log (2*π) - log k/2 := by
  have he := refinement (m := k) (k := 2)
  rw [Nat.mul_comm,refinement,fiber_two,Nat.cast_two] at he
  rw [log_mul two_ne_zero pi_pos.ne']
  linarith

/-- The logarithmic Gauss formula at every positive real argument. -/
theorem log_formula (hs : 0 < s) :
    fiber k s = log (Gamma s) + ((k : ℝ)-1)/2 * log (2*π) + (1/2-s) * log k := by
  rw [multiplication (NeZero.pos k) hs,constant]
  ring

/-- Gauss multiplication, written with input s so the arguments run
over (s+j)/k. Powers on the right are positive real powers. -/
theorem formula (hs : 0 < s) :
    (∏ j ∈ Finset.range k, Gamma ((s+j)/k)) =
      Gamma s * (2*π) ^ (((k : ℝ)-1)/2) * (k : ℝ) ^ (1/2-s) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hp (j : ℕ) := Gamma_pos_of_pos (show 0 < (s+j)/k by positivity)
  have h1 := Gamma_pos_of_pos hs
  have h2 := rpow_pos_of_pos (show 0 < 2*π by positivity) (((k : ℝ)-1)/2)
  have h3 := rpow_pos_of_pos hk (1/2-s)
  refine log_injOn_pos (prod_pos (fun j _ ↦ hp j)) (mul_pos (mul_pos h1 h2) h3) ?_
  rw [log_prod (fun j _ ↦ (hp j).ne'),log_mul (mul_pos h1 h2).ne' h3.ne',
    log_mul h1.ne' h2.ne',log_rpow hk,log_rpow (show 0 < 2*π by positivity)]
  exact log_formula hs

end Gauss


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
