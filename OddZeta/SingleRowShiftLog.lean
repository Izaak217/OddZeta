module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSharpShort
public import OddZeta.SingleRowRates
/-! # OddZeta.SingleRowShiftLog · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The factor (A/B)^4 for one unit of delay. -/
noncomputable def decay (A : ℕ) : ℝ := ((A:ℝ)/(A+1))^4

/-- Positive decay at a positive slope. -/
theorem decay_pos {A : ℕ} (hA : 0<A) : 0 < decay A := by unfold decay; positivity

/-- A short positive increment changes a logarithm by at most
the increment divided by any lower bound on the initial point. -/
theorem log_increment {j u i t : ℕ} (hj : 0<j) (hu : j≤u) (hi : i≤t) :
    log u ≤ log (u+i:ℕ) ∧ log (u+i:ℕ) ≤ log u + (t:ℝ)/j := by
  have hu' : 0<u := hj.trans_le hu
  have hx := log_le_sub_one_of_pos (show (0:ℝ)<((u+i:ℕ):ℝ)/u by positivity)
  rw [log_div (by positivity) (by positivity),Nat.cast_add,add_div,
    div_self (by positivity : (u:ℝ)≠0)] at hx
  have h : (i:ℝ)/u ≤ (t:ℝ)/j := div_le_div₀ (by positivity) (Nat.cast_le.mpr hi)
    (by positivity) (Nat.cast_le.mpr hu)
  rw [Nat.cast_add]
  exact ⟨log_le_log (by positivity) (by simp),by linarith only [hx,h]⟩

/-- The exact recurrence for the real value of U. -/
theorem shift_step (A j t : ℕ) :
    (shiftProduct A j (t+1):ℝ) = (shiftProduct A j t:ℝ) *
      (((A*j+t:ℕ):ℝ)/(((A+1)*j+(t+1):ℕ):ℝ))^4 := by
  rw [shiftProduct,shiftProduct,prod_range_succ,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast,show j+A*j+t+1=(A+1)*j+(t+1) by ring]

/-- Every factor of U is positive. -/
theorem shift_pos {A j : ℕ} (hA : 0<A) (hj : 0<j) (t : ℕ) :
    0 < (shiftProduct A j t:ℝ) := by
  induction t with
  | zero => simp [shiftProduct]
  | succ t ih => rw [shift_step]; positivity

/-- Each factor has logarithm close to the fixed decay exponent. -/
theorem shift_step_log {A j : ℕ} (hA : 0<A) (hj : 0<j) (t : ℕ) :
    |log ((((A*j+t:ℕ):ℝ)/(((A+1)*j+(t+1):ℕ):ℝ))^4) - log (decay A)| ≤
      4 * ((t:ℝ)+1)/j := by
  have h₁ := log_increment hj (Nat.le_mul_of_pos_left _ hA) (show t≤t+1 by omega)
  have h₂ := log_increment hj (Nat.le_mul_of_pos_left _ (show 0<A+1 by omega)) (le_refl (t+1))
  have h₃ : log ((A:ℝ)/(A+1)) = log (A*j:ℕ) - log ((A+1)*j:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  rw [decay,log_pow,log_pow,log_div (by positivity) (by positivity),h₃,
    Nat.cast_ofNat,abs_le,mul_div_assoc]
  rw [Nat.cast_add t,Nat.cast_one] at h₁ h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- A uniform error bound for replacing U by (A/B)^(4t).
There is no size restriction on t in the inequality. -/
theorem shift_log {A j : ℕ} (hA : 0<A) (hj : 0<j) (t : ℕ) :
    |log (shiftProduct A j t:ℝ) - (t:ℝ)*log (decay A)| ≤ 4*(t:ℝ)^2/j := by
  induction t with
  | zero => simp [shiftProduct]
  | succ t ih =>
    rw [shift_step,log_mul (shift_pos hA hj t).ne' (by positivity),Nat.cast_succ,add_mul (t:ℝ),one_mul,
      add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add ih (shift_step_log hA hj t)).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) t])
      (by positivity)

end OddZeta.SingleRow

#lint+ docBlameThm

