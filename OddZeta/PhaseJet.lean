module

import Batteries.Tactic.Lint
public import OddZeta.PhaseMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseJet · v0.3.1

The third-order estimate needed for the small conic argument.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


open Kernel
variable {A k B : ℕ}

/-- The next derivative coefficient in the restored expansion. -/
def secondDerivativeMean (A e k : ℕ) : ℝ :=
  2*middle A/(3*endpoints A^2)*shiftedJet A e k 2 +
  (10*endpoints A+3)/endpoints A^2*shiftedJet A e k 3 +
  28*middle A/(3*endpoints A^2)*shiftedJet A e k 4 +
  2/endpoints A^2*shiftedJet A e k 5

set_option maxHeartbeats 800000 in
/-- The restored derivative expectation to two reciprocal orders. -/
theorem derivative3 {w : ℕ → ℝ → ℝ} (M : Law A w) (hA : 0 < A) (hk : 0 < k) (B : ℕ) :
    WindowErr A B 3 (fun n e => multiplier A e * expect w n (deriv (tilt e (g k))) -
      (shiftedJet A e k 1 + derivMean A e k * eps n + secondDerivativeMean A e k * eps n^2)) := by
  have H := regular_deriv hA hk
  have ha := (M.five H B).plus (WindowErr.coeff M.first.error H 1)
  have hb := ha.plus (WindowErr.coeff M.second.error H 2)
  have hc := hb.plus (WindowErr.coeff M.third.error H 3)
  refine (hc.plus (WindowErr.coeff M.fourth.error H 4)).eq ?_
  intro n hn e
  simp only [sum_range_succ, sum_range_zero, M.mass n hn, deriv_coefficient]
  norm_num [Nat.factorial,derivMean,secondDerivativeMean]
  ring

/-- Identify the leading coefficients without expanding the cubic moment. -/
theorem main4 {w : ℕ → ℝ → ℝ} (M : Law A w) (hA : 0 < A) (hk : 0 < k) (hB : 0 < B) :
    ∃ d : ℕ → ℝ, WindowErr A B 4 (fun n e => multiplier A e * expect w n (tilt e (g k)) -
      (shiftedJet A e k 0 + firstMean A e k * eps n + secondMean A e k * eps n^2 +
        d e * eps n^3)) := by
  obtain ⟨a,b,c,d,hh⟩ := developed_expect M (regular_test hA hk) B
  have he := (M.main hA hk B).minus (hh.weaken (by decide : 3 ≤ 4))
  refine ⟨d,hh.eq ?_⟩
  intro n _ e
  have hu : Err 3 (fun m => a e - shiftedJet A e k 0 +
      (b e - firstMean A e k) * eps m + (c e - secondMean A e k) * eps m^2) :=
    ((fixed he hB e).minus ((Err.basic 3).scale (d e))).eq (by intros; ring)
  obtain ⟨ha,hb,hc⟩ := unique_quadratic hu
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hc]

set_option maxHeartbeats 1000000 in
/-- Uniform expansion to one order beyond the estimate for all delays. -/
theorem ray3 (hA : 0 < A) (hk : 0 < k) (hB : 0 < B) :
    ∃ d : ℕ → ℝ, WindowErr A B 3 (fun n e => multiplier A e * Witness.ray k A n e -
      (slope A k*n + Ray.lambda A e k + Ray.rho A e k/(n:ℝ) + d e/(n:ℝ)^2)) := by
  have M := density_law hA
  obtain ⟨c, hc⟩ := main4 M hA hk hB
  have h := (hc.mul_n.scale (middle A)).minus (derivative3 M hA hk B)
  refine ⟨fun e => (middle A*c e - secondDerivativeMean A e k)/(k+2).factorial,
    (h.scale (((k+2).factorial:ℝ)⁻¹)).eq ?_⟩
  intro n hn e
  have hp : (n:ℝ) ≠ 0 := by positivity
  have hf : ((k+2).factorial:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [mul_inv_cancel_left₀ hf,ray_eq hA hn,mul_sub ((k+2).factorial:ℝ),
    mul_left_comm _ (multiplier A e),tilted_mean hA hn hk,
    mul_add ((k+2).factorial:ℝ),mul_add ((k+2).factorial:ℝ),
    mul_add ((k+2).factorial:ℝ),
    ← mul_assoc ((k+2).factorial:ℝ),← slope_identity hA e,
    ← lambda_identity hA,← mul_div_assoc ((k+2).factorial:ℝ),← rho_identity hA,eps]
  field_simp
  ring

/-- The reciprocal-square coefficient is polynomially bounded on the same window. -/
theorem ray_control (hA : 0 < A) (hk : 0 < k) (hB : 0 < B) :
    ∃ d : ℕ → ℝ, WindowErr A B 0 (fun _ e => d e) ∧
      WindowErr A B 3 (fun n e => multiplier A e * Witness.ray k A n e -
      (slope A k*n + Ray.lambda A e k + Ray.rho A e k/(n:ℝ) + d e/(n:ℝ)^2)) := by
  obtain ⟨d,hd⟩ := ray3 hA hk hB
  refine ⟨d,?_,hd⟩
  apply ((Ray.expansion hA hk B).minus (hd.weaken (by decide : 2 ≤ 3))).mul_n.mul_n.eq
  intro n hn e
  field_simp
  ring

end OddZeta.Search.Phase
end

#lint+ docBlameThm
