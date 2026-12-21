module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaRationalMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complementary parameters and the elementary rational integral · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {q m n : ℕ} {x t : ℝ}

/-- The powers with a common denominator cancel when the two
parameters sum to one. -/
theorem complementary_density (hq : 0 < q) (hs : m+n = q) (hx : 0 < x) :
    betaDensity ((m : ℝ)/q) ((n : ℝ)/q) (rationalMap q x) =
      (x^q)^((m : ℝ)/q-1) * (1+x^q) := by
  have hxq := pow_pos hx q
  have hp := add_pos one_pos hxq
  have he : 1 - x^q/(1+x^q) = 1/(1+x^q) := by
    rw [one_sub_div hp.ne',add_sub_cancel_right]
  have hk : (m : ℝ)/q-1 + ((n : ℝ)/q-1) = -1 := by
    rw [sub_add_sub_comm,← add_div,← Nat.cast_add,hs,div_self (Nat.cast_ne_zero.mpr hq.ne')]
    norm_num
  rw [betaDensity,rationalMap,he,div_rpow hxq.le hp.le,div_rpow zero_le_one hp.le,
    one_rpow,div_mul_div_comm,mul_one,← rpow_add hp,hk,rpow_neg_one,div_inv_eq_mul]

/-- The derivative supplies one of the two denominator powers. -/
theorem complementary_pull (hq : 0 < q) (hm : 0 < m) (hs : m+n = q) (hx : 0 < x) :
    jacobian q x * betaDensity ((m : ℝ)/q) ((n : ℝ)/q) (rationalMap q x) =
      elementary q m x := by
  have hp := add_pos one_pos (pow_pos hx q)
  rw [complementary_density hq hs hx,jacobian,elementary,← cancel_power hq hm hx]
  field_simp

/-- Substitution u = x^q/(1+x^q), including the lower endpoint of the
actual unregularized interval integral. -/
theorem complementary_substitute (hq : 0 < q) (hm : 0 < m) (hs : m+n = q)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (elementary q m) volume 0 (upper q t) ∧
      value ((m : ℝ)/q) ((n : ℝ)/q) t =
        ∫ x in (0 : ℝ)..upper q t, elementary q m x := by
  refine substitute (f := rationalMap q) (f' := jacobian q) (by positivity) ht
    (upper_pos q ht) ?_ ?_ ?_ ?_ (rational_end hq ht) ?_
  · exact fun _ hx ↦ (rational_deriv q hx.1).1.continuousAt.continuousWithinAt
  · exact fun _ hx ↦ (rational_deriv q hx.1.le).1
  · exact fun _ hx ↦ (rational_deriv q hx.1.le).2
  · simp [rationalMap,hq.ne']
  · exact fun _ hx ↦ complementary_pull hq hm hs hx.1

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
