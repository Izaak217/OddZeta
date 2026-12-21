module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSmooth
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerBoundary · v3.0.0

The regular part on the axes is an elementary logarithmic
correction, computed without asymptotic limits.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- The geometric polynomial at a zero second argument. -/
theorem geo_zero (hq : 0 < q) (w : ℂ) : geo q 0 w = w^(q-1) := by
  unfold geo
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hq)]
  · simp
  exact fun _ _ hi => by rw [zero_pow hi,zero_mul]

/-- The real integrand on the lower axis. -/
def boundary (q : ℕ) (x : ℝ) : ℝ := x^(q-1)/(Y q x*(1+Y q x))

/-- Exact restriction of the regular part to the axis. -/
theorem smooth_zero (k : Slot q) (x : ℝ) :
    smooth k x 0 = (boundary q x:ℂ) := by
  rw [smooth,Complex.ofReal_zero,mul_zero,geo_zero (level_pos k),denom,Y_zero (level_pos k),
    boundary,add_comm (Y q x:ℂ)]
  push_cast
  rfl

/-- The elementary correction is an actual primitive on the lower edge. -/
theorem correction_deriv (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (correction q) (boundary q x) x := by
  have hy := Y_pos hq hx
  have hd : 1+Y q x ≠ 0 := by positivity
  have hc : 2/(1+Y q x) ≠ 0 := by positivity
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h := (((hasDerivAt_const x (2:ℝ)).fun_div
    ((Y_deriv hq hx).const_add 1) hd).log hc).const_mul (2/(q:ℝ))
  convert h using 1
  · rfl
  unfold rate boundary
  field_simp
  ring

/-- The constant at the origin is exactly zero. -/
theorem correction_zero (hq : 0 < q) : correction q 0 = 0 := by
  rw [correction,Y_zero hq]
  norm_num

/-- Exact lower-edge integral. -/
theorem remainder_zero (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) :
    remainder k s 0 = (correction q s:ℂ) := by
  have hi := smooth_integrable k hs (show (0:ℝ) ∈ Ico 0 1 by simp)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (correction q x:ℂ))
    (fun x hx => (show HasDerivAt (fun y : ℝ => (correction q y:ℂ)) (smooth k x 0) x by
      rw [smooth_zero]
      exact (correction_deriv (level_pos k) (interior hs hx)).ofReal_comp)) hi
  rwa [correction_zero (level_pos k),Complex.ofReal_zero,sub_zero] at h


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
