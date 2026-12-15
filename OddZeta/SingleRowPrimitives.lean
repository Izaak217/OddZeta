module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.RaysAsymptotic
import Mathlib.Tactic.FinCases
/-! # OddZeta.SingleRowPrimitives · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Asym Asym.Ray

/-- An elementary antidifference for powers one through four, now with
the cubic endpoint corrections retained. -/
noncomputable def anti (d : ℕ) (x : ℝ) : ℝ :=
  match d with
  | 1 => log x - 1/x/2 - (1/x)^2/12
  | 2 => -(1/x) - (1/x)^2/2 - (1/x)^3/6
  | 3 => -(1/x)^2/2 - (1/x)^3/2
  | _ => -(1/x)^3/3

/-- The logarithmic increment actually has a fifth-order remainder. -/
theorem logarithmic_fifth {x : ℝ} (hx : 0 < x) : |logErr x| ≤ x^5 := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope logErr
    (fun y => y^4 / (6*(1+y)^3)) hx
    (fun y hy => (logErr_deriv hy.1).continuousAt.continuousWithinAt)
    (fun y hy => logErr_deriv hy.1.le)
  have h0 : logErr 0 = 0 := by simp [logErr]
  rw [h0,sub_zero,sub_zero,eq_div_iff hx.ne'] at e
  have hp : 0 < c := hc.1
  have hd : 1 ≤ 6*(1+c)^3 := by
    have hz : 1 ≤ (1+c)^3 := one_le_pow₀ (by linarith)
    linarith
  rw [← e,abs_of_nonneg (by positivity),pow_succ x 4]
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (by positivity) hd).trans (pow_le_pow_left₀ hp.le hc.2.le _)) hx.le

/-- The logarithmic antidifference has an extra order of cancellation. -/
theorem anti_one {x : ℝ} (hx : 1 ≤ x) :
    |anti 1 (x+1)-anti 1 x-1/x^1| ≤ 3*(1/x)^5 := by
  have hp : 0 < x := by linarith
  have ht := logarithmic_fifth (by positivity : 0 < 1/x)
  have he : anti 1 (x+1)-anti 1 x-1/x^1=logErr (1/x) := by
    rw [anti,anti,logErr,show 1+1/x=(x+1)/x by field_simp,log_div (by positivity) hp.ne']
    field_simp
    ring
  rw [he]
  exact ht.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- The three rational antidifferences have fifth-order errors by direct
multiplication with positive denominators. -/
theorem anti_higher {x : ℝ} (hx : 1 ≤ x) {d : ℕ} (h : d=2 ∨ d=3 ∨ d=4) :
    |anti d (x+1)-anti d x-1/x^d| ≤ 3*(1/x)^5 := by
  have hp : 0 < x := by linarith
  rcases h with rfl | rfl | rfl <;> simp only [anti,abs_le] <;> constructor <;>
    field_simp <;> nlinarith only [hp,hx,sq_nonneg x,show 0 < x^3 by positivity,
      show 0 < x^4 by positivity,show 0 < x^5 by positivity,show 0 < x^6 by positivity]

/-- The endpoint approximation for a closed interval of reciprocal powers. -/
noncomputable def endpointsSum (A d n : ℕ) : ℝ :=
  anti d (((A:ℝ)+1)*n)-anti d ((A:ℝ)*n) + 1/(((A:ℝ)+1)*n)^d

/-- Uniform fourth-order remainder in each reciprocal sum. -/
theorem harmonic_fourth {A d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) (hd' : d ≤ 4) :
    Err 4 (fun n => harmonic A n d - endpointsSum A d n) := by
  have h (x : ℝ) (hx : 1 ≤ x) : |anti d (x+1)-anti d x-1/x^d| ≤ 3*(1/x)^5 := by
    by_cases h1 : d=1
    · subst d; exact anti_one hx
    exact anti_higher hx (by omega)
  apply Err.bound 3
  intro n hn
  let f := fun i : ℕ => anti d ((A*n+i:ℕ):ℝ)
  let a := fun i : ℕ => 1 / ((A*n+i:ℕ):ℝ)^d
  have hi (i : ℕ) : (n:ℝ) ≤ ((A*n+i:ℕ):ℝ) := by
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n hA).trans (Nat.le_add_right _ _))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (i : ℕ) : |f (i+1) - f i - a i| ≤ 3*(1/(n:ℝ))^5 := by
    unfold f a
    rw [← Nat.add_assoc, Nat.cast_succ]
    exact (h _ (hn'.trans (hi i))).trans (by gcongr; exact_mod_cast hi i)
  have hs : |∑ i ∈ range n, (f (i+1) - f i - a i)| ≤ 3*(1/(n:ℝ))^4 := by
    calc
      _ ≤ ∑ i ∈ range n, |f (i+1) - f i - a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, 3*(1/(n : ℝ))^5 := sum_le_sum (fun i _ => he i)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rw [sum_sub_distrib, sum_range_sub] at hs
  rw [Ray.harmonic, sum_range_succ,endpointsSum]
  have e2 : ((A*n+n:ℕ):ℝ) = ((A:ℝ)+1)*n := by push_cast; ring
  rw [e2, add_sub_add_right_eq_sub, abs_sub_comm]
  simpa only [f,a,Nat.add_zero,e2,Nat.cast_mul,eps] using hs

end OddZeta.SingleRow

#lint+ docBlameThm

