module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowShiftLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # OddZeta.SingleRowShiftLimit · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter
open scoped Topology

variable {ι : Type*} {u : Filter ι} {j e : ι → ℕ} {C : ℝ} {A : ℕ}

/-- A logarithmic shift is negligible compared with the order. -/
theorem shift_negligible (hj : Tendsto j u atTop)
    (he : ∀ᶠ i in u, (e i:ℝ) ≤ C*log (j i)) :
    Tendsto (fun i => (e i:ℝ)/(j i)) u (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hj)
  have h₁ := h.const_mul C
  rw [mul_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h₁
  filter_upwards [he] with i hi
  simp only [Function.comp_apply]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi (by positivity)

/-- A logarithmic delay contributes a negligible quadratic error. -/
theorem shift_square (hj : Tendsto j u atTop)
    (he : ∀ᶠ i in u, (e i:ℝ) ≤ C*log (j i)) (a : ℕ) :
    Tendsto (fun i => 4*((e i+a:ℕ):ℝ)^2 / (j i)) u (𝓝 0) := by
  have hj' := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hj
  have h := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) one_pos).tendsto_div_nhds_zero.comp hj'
  simp only [Function.comp_def,rpow_natCast,rpow_one] at h
  have h₁ := h.const_mul (4*(C+a)^2)
  rw [mul_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h₁
  filter_upwards [he,(tendsto_log_atTop.comp hj').eventually
    (eventually_ge_atTop (1:ℝ))] with i hi hl
  change 1≤log (j i) at hl
  have hs : (((e i+a:ℕ):ℝ)) ≤ (C+a)*log (j i) := by
    rw [Nat.cast_add,add_mul]
    exact add_le_add hi (le_mul_of_one_le_right (by positivity) hl)
  rw [← mul_div_assoc, mul_assoc 4, ← mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity))
    (by positivity)

/-- Uniform normalized limit of U at e+a. The index filter can carry
both the order and the delay. Only j tends to infinity. -/
theorem shift_limit (hA : 0<A) (hj : Tendsto j u atTop)
    (he : ∀ᶠ i in u, (e i:ℝ) ≤ C*log (j i)) (a : ℕ) :
    Tendsto (fun i => (shiftProduct A (j i) (e i+a):ℝ) / decay A ^ e i)
      u (𝓝 (decay A ^ a)) := by
  have hd := decay_pos hA
  have ht : Tendsto (fun i => log ((shiftProduct A (j i) (e i+a):ℝ) / decay A ^ e i))
      u (𝓝 (log (decay A ^ a))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ (shift_square hj he a)
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
    rw [Real.dist_eq,log_div (shift_pos hA hi _).ne' (by positivity),log_pow,log_pow,
      sub_sub,← add_mul,← Nat.cast_add]
    exact shift_log hA hi _
  have hf := ht.rexp
  rw [exp_log (by positivity)] at hf
  refine hf.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
  exact exp_log (div_pos (shift_pos hA hi _) (by positivity))

/-- The unnormalized fixed-length product used in the step of Q. -/
theorem fixed_shift_limit (hA : 0<A) (a : ℕ) :
    Tendsto (fun j : ℕ => (shiftProduct A j a:ℝ)) atTop (𝓝 (decay A ^ a)) := by
  simpa only [zero_add,pow_zero,div_one,id_eq] using shift_limit (e:=fun _ => 0) (C:=0) hA
    tendsto_id (Eventually.of_forall (fun _ => by simp)) a

end OddZeta.SingleRow

#lint+ docBlameThm

