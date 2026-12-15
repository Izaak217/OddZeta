module

import Batteries.Tactic.Lint
public import OddZeta.SingleRowMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseSums · v0.3.1

Exact rational endpoint coefficients for the five cumulants needed by the algorithm.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


/-- Logarithmic step error with the fourth reciprocal term retained. -/
def logStep (x : ℝ) : ℝ := logErr x + ((x/(1+x))^4-x^4)/120

/-- Differentiation after the cancellation of the first five powers. -/
theorem logStep_deriv {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt logStep (-(y^6*(5+5*y+y^2))/(30*(1+y)^5)) y := by
  have h : 1+y ≠ 0 := by positivity
  have a := hasDerivAt_id' y
  have c := a.div (a.const_add 1) h
  convert (logErr_deriv hy).add ((((c.pow 4).sub (a.pow 4))).div_const 120) using 1
  · rfl
  · simp only [Pi.div_apply,Nat.cast_ofNat,Nat.reduceSub,mul_one,one_mul]
    field_simp
    ring

/-- A uniform bound for the logarithmic step error. -/
theorem logStep_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : |logStep x| ≤ x^6 := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope logStep
    (fun y => -(y^6*(5+5*y+y^2))/(30*(1+y)^5)) hx
    (fun y hy => (logStep_deriv hy.1).continuousAt.continuousWithinAt)
    (fun y hy => logStep_deriv hy.1.le)
  have h0 : logStep 0 = 0 := by simp [logStep,logErr]
  rw [h0,sub_zero,sub_zero,eq_div_iff hx.ne'] at e
  have hp : 0 < c := hc.1
  have ht : c ≤ 1 := hc.2.le.trans hu
  have hd : 5+5*c+c^2 ≤ 30*(1+c)^5 := by
    have hz : 1 ≤ (1+c)^5 := one_le_pow₀ (by linarith)
    linarith [pow_le_one₀ hp.le ht (n := 2)]
  rw [← e,neg_div,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
  calc
    _ ≤ c^6 * x := by
      gcongr
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ x^6 * 1 := by gcongr; exact hc.2.le
    _ = _ := mul_one _

/-- Discrete primitives at the five relevant exponents. -/
def primitive5 (d : ℕ) (x : ℝ) : ℝ :=
  match d with
  | 1 => log x - 1/x/2 - (1/x)^2/12 + (1/x)^4/120
  | 2 => -(1/x) - (1/x)^2/2 - (1/x)^3/6
  | 3 => -(1/x)^2/2 - (1/x)^3/2 - (1/x)^4/4
  | 4 => -(1/x)^3/3 - (1/x)^4/2
  | _ => -(1/x)^4/4

set_option maxHeartbeats 1500000 in
/-- All five discrete derivatives approximate their terms to sixth order. -/
theorem primitive5_bound {x : ℝ} (hx : 1 ≤ x) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 5) :
    |primitive5 d (x+1)-primitive5 d x-1/x^d| ≤ 20*(1/x)^6 := by
  have hp : 0 < x := by linarith
  by_cases h : d=1
  · subst d
    have he : primitive5 1 (x+1)-primitive5 1 x-1/x^1=logStep (1/x) := by
      rw [primitive5,primitive5,logStep,logErr,show 1+1/x=(x+1)/x by field_simp,
        log_div (by positivity) hp.ne']
      field_simp
      ring
    rw [he]
    exact (logStep_bound (by positivity) (by exact div_le_one_of_le₀ hx hp.le)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  rcases (show d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [primitive5,abs_le] <;> constructor <;>
    field_simp <;> nlinarith only [hp,hx,sq_nonneg x,show 0 < x^3 by positivity,
      show 0 < x^4 by positivity,show 0 < x^5 by positivity,show 0 < x^6 by positivity]

/-- Closed interval endpoint formula. -/
def endpoints5 (A d n : ℕ) : ℝ :=
  primitive5 d (((A:ℝ)+1)*n)-primitive5 d ((A:ℝ)*n) + 1/(((A:ℝ)+1)*n)^d

/-- A fifth-order error on summing the discrete derivatives. -/
theorem harmonic5 {A d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) (hd' : d ≤ 5) :
    Err 5 (fun n => Ray.harmonic A n d - endpoints5 A d n) := by
  have h (x : ℝ) (hx : 1 ≤ x) : |primitive5 d (x+1)-primitive5 d x-1/x^d| ≤ 20*(1/x)^6 :=
    primitive5_bound hx hd hd'
  apply Err.bound 20
  intro n hn
  let f := fun i : ℕ => primitive5 d ((A*n+i:ℕ):ℝ)
  let a := fun i : ℕ => 1 / ((A*n+i:ℕ):ℝ)^d
  have hi (i : ℕ) : (n:ℝ) ≤ ((A*n+i:ℕ):ℝ) := by
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n hA).trans (Nat.le_add_right _ _))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (i : ℕ) : |f (i+1) - f i - a i| ≤ 20*(1/(n:ℝ))^6 := by
    unfold f a
    rw [← Nat.add_assoc, Nat.cast_succ]
    exact (h _ (hn'.trans (hi i))).trans (by gcongr; exact_mod_cast hi i)
  have hs : |∑ i ∈ range n, (f (i+1) - f i - a i)| ≤ 20*(1/(n:ℝ))^5 := by
    calc
      _ ≤ ∑ i ∈ range n, |f (i+1) - f i - a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, 20*(1/(n : ℝ))^6 := sum_le_sum (fun i _ => he i)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rw [sum_sub_distrib, sum_range_sub] at hs
  rw [Ray.harmonic, sum_range_succ,endpoints5]
  have e2 : ((A*n+n:ℕ):ℝ) = ((A:ℝ)+1)*n := by push_cast; ring
  rw [e2, add_sub_add_right_eq_sub, abs_sub_comm]
  simpa only [f,a,Nat.add_zero,e2,Nat.cast_mul,eps] using hs

end OddZeta.Search.Phase
end

#lint+ docBlameThm
