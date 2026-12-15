module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowShiftLimit
/-! # OddZeta.SingleRowCoefficientLimit · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter
open scoped Topology

variable {ι : Type*} {u : Filter ι} {j e : ι → ℕ} {C : ℝ} {A : ℕ}

/-- The coefficient in the limit of the column after removal of the
delay factor and the order. The order step has a quadratic coefficient. -/
noncomputable def columnWeight (A t : ℕ) : ℝ :=
  if t=A then (2*(A:ℝ)^2+6*A+5)/4 else 1+2*(A:ℝ)

/-- The delayed start, divided by the order, tends uniformly to A. -/
theorem column_start (A : ℕ) (hj : Tendsto j u atTop)
    (he : ∀ᶠ i in u, (e i:ℝ) ≤ C*log (j i)) (t : ℕ) :
    Tendsto (fun i => ((A*j i + e i + t:ℕ):ℝ) / (j i)) u (𝓝 (A:ℝ)) := by
  have h₁ := shift_negligible hj he
  have h₂ : Tendsto (fun i => (t:ℝ)/(j i)) u (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hj)
  have h₃ := (h₁.const_add (A:ℝ)).add h₂
  rw [add_zero,add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
  push_cast
  field_simp

/-- Uniform limit of the common linear denominator after scaling. -/
theorem column_slope (hj : Tendsto j u atTop) (a b : ℕ) :
    Tendsto (fun i => ((a*j i+b:ℕ):ℝ)/(j i)) u (𝓝 (a:ℝ)) := by
  simpa only [add_zero] using column_start (e:=fun _ => 0) (C:=0) a hj
    (Eventually.of_forall (fun _ => by simp)) b

/-- Both types of multipliers in T have finite, positive leading terms. -/
theorem coefficient_limit (hA : 0<A) (hj : Tendsto j u atTop)
    (he : ∀ᶠ i in u, (e i:ℝ) ≤ C*log (j i)) (t : ℕ) :
    Tendsto (fun i => (coefficient A t (j i) (A*j i+e i+t):ℝ) /
      ((4*j i+2:ℕ):ℝ) / (j i)) u (𝓝 (columnWeight A t)) := by
  have hy := column_start A hj he t
  rw [columnWeight]
  split
  · rename_i ht
    have h₀ : Tendsto (fun i => (1:ℝ)/(j i)) u (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hj)
    have hm : Tendsto (fun i => ((A*j i+e i+t-1:ℕ):ℝ)/(j i)) u (𝓝 (A:ℝ)) := by
      have h := hy.sub h₀
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
      have hp := Nat.mul_pos hA hi
      rw [← sub_div,Nat.cast_sub (by omega : 1≤A*j i+e i+t),Nat.cast_one]
    have hz := column_slope hj 1 1
    simp only [one_mul,Nat.cast_one] at hz
    have hd := column_slope hj 4 2
    rw [Nat.cast_ofNat] at hd
    have hl := ((((hm.pow 2).const_mul 2).add ((hz.const_mul 6).mul hm)).add
      ((hz.pow 2).const_mul 5)).div hd (by norm_num)
    simp only [mul_one,one_pow] at hl
    refine hl.congr' ?_
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Pi.div_apply,coefficient,ite_eq_left ht,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    field_simp
  · rename_i ht
    refine ((hy.const_mul 2).const_add 1).congr' ?_
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
    rw [coefficient,ite_eq_right ht,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity),
      Nat.cast_add (j i),Nat.cast_mul 2,Nat.cast_ofNat]
    field_simp

end OddZeta.SingleRow

#lint+ docBlameThm

