module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterBoundary
public import OddZeta.V3.QuotientAlternating
public import Mathlib.Algebra.Order.Floor.Semifield

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic boundary of the same series · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Unified


open Finset Filter
open scoped Topology Classical

/-- The mean-zero profile giving the logarithm. -/
def logProfile (p n : ℕ) : ℝ :=
  if p ∣ n+1 then 1 - (p : ℝ) else 1

/-- The profile has period p. -/
theorem log_period (p : ℕ) : Function.Periodic (logProfile p) p := by
  intro n
  simp [logProfile, show n+p+1 = n+1+p by omega, Nat.dvd_add_self_right]

/-- The exact identity holds at every truncation, including nonmultiples. -/
theorem log_finite {p : ℕ} (hp : 0 < p) (N : ℕ) :
    ∑ n ∈ range N, logProfile p n / ((n : ℝ)+1) =
      (harmonic N : ℝ) - (harmonic (N/p) : ℝ) := by
  induction N with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [sum_range_succ, ih, harmonic_succ]
    by_cases h : p ∣ n+1
    · rw [Nat.succ_div_of_dvd h, harmonic_succ, logProfile, ite_eq_left h]
      have he : (n : ℝ)+1 = (p : ℝ)*(((n/p : ℕ) : ℝ)+1) := by
        exact_mod_cast (show n+1 = p*(n/p+1) by
          rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h])
      push_cast
      rw [he]
      field_simp
      ring
    · rw [Nat.succ_div_of_not_dvd h, logProfile, ite_eq_right h]
      push_cast
      ring

/-- Ordered convergence on the unit circle, without rearranging a conditional sum. -/
theorem log_limit {p : ℕ} (hp : 0 < p) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, logProfile p n / ((n : ℝ)+1))
      atTop (𝓝 (Real.log p)) := by
  have hq : Tendsto (fun n : ℕ => n/p) atTop atTop := by
    apply tendsto_atTop.2
    exact fun b => eventually_atTop.2 ⟨b*p, fun _ hn => (Nat.le_div_iff_mul_le hp).2 hn⟩
  have hr : Tendsto (fun n : ℕ => ((n/p : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (p : ℝ)⁻¹) := by
    have h := (tendsto_nat_floor_mul_div_atTop
      (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using h
  have h := Real.tendsto_harmonic_sub_log
  have hh := (h.sub (h.comp hq)).sub (hr.log (by positivity))
  rw [sub_self, Real.log_inv, sub_neg_eq_add, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0, hq.eventually (eventually_gt_atTop 0)] with n hn hnp
  simp only [Function.comp_apply, log_finite hp]
  rw [Real.log_div (by positivity) (by positivity)]
  ring

/-- A prime logarithm in precisely the same convention as the L-values. -/
theorem log_boundary {p : ℕ} (hp : 0 < p) :
    Character.HasBoundarySum (fun n => (logProfile p n : ℂ)) 1 ((Real.log p : ℝ) : ℂ) := by
  simpa [Character.HasBoundarySum, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp (log_limit hp)

end OddZeta.V3.Unified

#lint+ docBlameThm
