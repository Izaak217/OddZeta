module

import Batteries.Tactic.Lint
public import OddZeta.RaysExpand
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysAsymptotic · v0.3.1

Uniform ray expansion with explicit slope, offset and nonzero inverse-linear term.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Real Kernel FreeStarts

variable {A k n : ℕ}

/-- At order zero the shifted exponential has value one at the center. -/
theorem shifted_zero (A e k : ℕ) : shiftedJet A e k 0 = shiftedJet A 0 k 0 := by
  simp [shiftedJet,test]

/-- The constant term after integration by parts. -/
theorem lambda_identity (hA : 0 < A) (e k : ℕ) :
    middle A * firstMean A e k - shiftedJet A e k 1 =
      (k+2).factorial * lambda A e k := by
  have hp : 0 < (A:ℝ) := by positivity
  have hf : 0 < ((k+2).factorial:ℝ) := by positivity
  unfold firstMean lambda middle endpoints
  dsimp only
  field_simp
  ring

set_option maxHeartbeats 500000 in
/-- The coefficient of the inverse index after integration by parts. -/
theorem rho_identity (hA : 0 < A) (e k : ℕ) :
    middle A * secondMean A e k - derivMean A e k =
      (k+2).factorial * rho A e k := by
  have hp : 0 < (A:ℝ) := by positivity
  have hf : 0 < ((k+2).factorial:ℝ) := by positivity
  unfold secondMean derivMean rho middle endpoints
  dsimp only
  field_simp
  ring

/-- The slope identity uses the same center for all delays. -/
theorem slope_identity (hA : 0 < A) (e k : ℕ) :
    middle A * shiftedJet A e k 0 = (k+2).factorial * slope A k := by
  rw [shifted_zero A e k,slope_eq_jet hA,middle,mul_div_cancel₀ _ (by positivity)]

set_option maxHeartbeats 800000 in
/-- The uniform analytic expansion on every polynomial multiplier window. -/
theorem expansion (hA : 0 < A) (hk : 0 < k) (B : ℕ) :
    WindowErr A B 2 (fun n e => multiplier A e * Witness.ray k A n e -
      (slope A k*n + lambda A e k + rho A e k/(n:ℝ))) := by
  have M := density_law hA
  have h := ((M.main hA hk B).mul_n.scale (middle A)).minus (M.derivative hA hk B)
  apply (h.scale (((k+2).factorial:ℝ)⁻¹)).eq
  intro n hn e
  have hp : (n:ℝ) ≠ 0 := by positivity
  have hf : ((k+2).factorial:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [mul_inv_cancel_left₀ hf,ray_eq hA hn,mul_sub ((k+2).factorial:ℝ),
    mul_left_comm _ (multiplier A e),tilted_mean hA hn hk,
    mul_add ((k+2).factorial:ℝ),mul_add ((k+2).factorial:ℝ),
    ← mul_assoc ((k+2).factorial:ℝ),← slope_identity hA e,
    ← lambda_identity hA,← mul_div_assoc ((k+2).factorial:ℝ),← rho_identity hA,eps]
  field_simp
  ring

/-- The multiplier has fixed rational base at every natural delay. -/
theorem multiplier_eq (hA : 0 < A) (e : ℕ) :
    multiplier A e = (((((A+1)^4:ℕ):ℝ))/((A^4:ℕ):ℝ))^e := by
  have h : point A = ((4:ℕ):ℝ)*log (((A:ℝ)+1)/A) := by norm_num [point]
  rw [multiplier,exp_nat_mul,h,exp_nat_mul,exp_log (by positivity),div_pow]
  push_cast
  rfl

/-- Any fixed logarithmic range is included in a polynomial multiplier window. -/
theorem budget (hA : 0 < A) (L : ℝ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → ∀ e : ℕ, (e:ℝ) ≤ L * log n →
      multiplier A e ≤ (n:ℝ)^B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (L * point A)
  refine ⟨B,fun n hn e he => ?_⟩
  apply (log_le_log_iff (exp_pos _) (by positivity)).mp
  rw [log_exp,log_pow]
  exact (mul_le_mul_of_nonneg_right he (point_pos hA).le).trans
    ((mul_right_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_right hB.le (log_nonneg (Nat.one_le_cast.mpr hn))))

/-- Section 4 expansion in its simultaneous logarithmic form. -/
theorem expansion_log (hA : 0 < A) (hk : 0 < k) (L : ℝ) :
    ∃ (K : ℝ) (b : ℕ), ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e:ℝ) ≤ L * log n →
      |multiplier A e * Witness.ray k A n e -
        (slope A k*n + lambda A e k + rho A e k/(n:ℝ))| ≤
        K*(1+(e:ℝ))^b/(n:ℝ)^2 := by
  obtain ⟨B,hB⟩ := budget hA L
  obtain ⟨K,b,h⟩ := (expansion hA hk B).bound
  refine ⟨K,b,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n H hn
  intro e he
  simpa only [eps, one_mul, inv_pow, div_eq_mul_inv] using H e (hB n hn e he)

/-- The remainder used in the fourteen coordinates, after multiplying
the expansion by the original index exactly once. -/
theorem remainder (hA : 0 < A) (hk : 0 < k) (B : ℕ) :
    WindowErr A B 1 (fun n e => (data hA hk).remainder n e
      (multiplier A e * Witness.ray k A n e)) := by
  apply (expansion hA hk B).mul_n.eq
  intro n hn e
  rw [Jet.remainder,data_offset,data_corr]
  change _ = (n:ℝ) * (_ - (slope A k * n + _)) - _
  field_simp
  ring

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
