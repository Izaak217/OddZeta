module

import Batteries.Tactic.Lint
public import OddZeta.RaysWindow
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysExpand · v0.3.1

The uniform first two orders of the normalized mean and derivative.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Kernel Real

variable {A : ℕ} {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ → ℝ}

namespace Law

/-- Only the first five terms survive to order two after restoring the
exponential factor. The discarded order rises with the chosen window. -/
theorem five (M : Law A w) (H : Regular A f) (B : ℕ) :
    WindowErr A B 3 (fun n e => multiplier A e * expect w n (f e) -
      ∑ i ∈ range 5, multiplier A e * coefficient A f e i * centered A w n i) := by
  obtain ⟨T,hT,h⟩ := M.averaged H (B+2)
  rw [show B+2+1 = 3+B by omega] at hT
  have hr := WindowErr.restore (A := A) (B := B) (d := 3) hT h
  have ht : WindowErr A B 3 (fun n e => ∑ i ∈ range (2*B+1),
      multiplier A e * coefficient A f e (5+i) * centered A w n (5+i)) := by
    apply WindowErr.sum _ (fun i n e =>
      multiplier A e * coefficient A f e (5+i) * centered A w n (5+i))
    intro i _
    exact WindowErr.coeff ((M.cost (5+i)).weaken (by omega)) H (5+i)
  apply (hr.plus ht).eq
  intro n _ e
  rw [show 2*(B+2)+2 = 5+(2*B+1) by omega,sum_range_add, mul_sub, mul_add,
    mul_sum, mul_sum]
  simp only [← mul_assoc]
  ring

end Law

/-- Restoring the fixed multiplier moves the exponential tilt to the ray center. -/
theorem test_eq (A e k : ℕ) : test A e k =
    fun t => multiplier A e * tilt e (g k) t := by
  funext t
  rw [test, multiplier, tilt, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- Recover the exact shifted derivatives in the displayed coefficients. -/
theorem test_coefficient (A k e i : ℕ) :
    multiplier A e * coefficient A (fun j => tilt j (g k)) e i =
      shiftedJet A e k i / i.factorial := by
  rw [coefficient,shiftedJet,test_eq,iteratedDeriv_const_mul_field]
  ring

/-- For the differentiated family the numerator index increases by one. -/
theorem deriv_coefficient (A k e i : ℕ) :
    multiplier A e * coefficient A (fun j => deriv (tilt j (g k))) e i =
      shiftedJet A e k (i+1) / i.factorial := by
  rw [coefficient,shiftedJet,test_eq,iteratedDeriv_const_mul_field,iteratedDeriv_succ']
  ring

/-- First coefficient of the test mean. -/
def firstMean (A e k : ℕ) : ℝ :=
  4*middle A/endpoints A*shiftedJet A e k 1 + 2/endpoints A*shiftedJet A e k 2

/-- Second coefficient of the test mean. -/
def secondMean (A e k : ℕ) : ℝ :=
  2*middle A/(3*endpoints A^2)*shiftedJet A e k 1 +
  (10*endpoints A+3)/endpoints A^2*shiftedJet A e k 2 +
  28*middle A/(3*endpoints A^2)*shiftedJet A e k 3 +
  2/endpoints A^2*shiftedJet A e k 4

/-- First coefficient of the derivative mean. -/
def derivMean (A e k : ℕ) : ℝ :=
  4*middle A/endpoints A*shiftedJet A e k 2 + 2/endpoints A*shiftedJet A e k 3

namespace Law

variable {k : ℕ}

set_option maxHeartbeats 800000 in
/-- Expansion of the rapidly tilted family through the second inverse power. -/
theorem main (M : Law A w) (hA : 0 < A) (hk : 0 < k) (B : ℕ) :
    WindowErr A B 3 (fun n e => multiplier A e * expect w n (tilt e (g k)) -
      (shiftedJet A e k 0 + firstMean A e k * eps n + secondMean A e k * eps n^2)) := by
  have H := regular_test hA hk
  have ha := (M.five H B).plus (WindowErr.coeff M.first.error H 1)
  have hb := ha.plus (WindowErr.coeff M.second.error H 2)
  have hc := hb.plus (WindowErr.coeff M.third.error H 3)
  refine (hc.plus (WindowErr.coeff M.fourth.error H 4)).eq ?_
  intro n hn e
  simp only [sum_range_succ, sum_range_zero, M.mass n hn, test_coefficient]
  norm_num [Nat.factorial,firstMean,secondMean]
  ring

set_option maxHeartbeats 600000 in
/-- The derivative mean needs only the first inverse power. -/
theorem derivative (M : Law A w) (hA : 0 < A) (hk : 0 < k) (B : ℕ) :
    WindowErr A B 2 (fun n e => multiplier A e * expect w n (deriv (tilt e (g k))) -
      (shiftedJet A e k 1 + derivMean A e k * eps n)) := by
  have H := regular_deriv hA hk
  have ha := ((M.five H B).weaken (by decide : 2 ≤ 3)).plus (WindowErr.coeff M.first.leading H 1)
  have hb := ha.plus (WindowErr.coeff M.second.leading H 2)
  have hc := hb.plus (WindowErr.coeff (M.cost 3) H 3)
  refine (hc.plus (WindowErr.coeff (M.cost 4) H 4)).eq ?_
  intro n hn e
  simp only [sum_range_succ, sum_range_zero, M.mass n hn, deriv_coefficient]
  norm_num [Nat.factorial,derivMean]
  ring

end Law

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
