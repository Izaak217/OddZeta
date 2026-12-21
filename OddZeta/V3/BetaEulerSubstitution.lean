module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerPath
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSubstitution · v3.0.0

The unregularized incomplete beta integral under the exact
monotone substitution u = x^q.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Standard real incomplete beta integrand. -/
def betaDensity (a b u : ℝ) : ℝ := u^(a-1)*(1-u)^(b-1)

/-- The ordinary, unregularized incomplete Euler integral. -/
def beta (s a b : ℝ) : ℝ := ∫ u in 0..s, betaDensity a b u

/-- The Jacobian and the fractional power cancel exactly for 0 < x < 1. -/
theorem beta_pull (a : Slot q) (hx : x ∈ Ioo (0:ℝ) 1) :
    ((q:ℝ)*x^(q-1))*betaDensity ((index a:ℝ)/q) (1/2) (x^q) =
      (q:ℝ)*first a x := by
  have hq := level_pos a
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hp := hx.1
  have hr := rad_pos hq (show x ∈ Ico (0:ℝ) 1 from ⟨hp.le,hx.2⟩)
  have he : (x^q)^((index a:ℝ)/q - 1) = x^(index a)/x^q := by
    rw [rpow_sub (pow_pos hp q),rpow_one,← rpow_natCast_mul hp.le,
      mul_div_cancel₀ _ hq',rpow_natCast]
  rw [betaDensity,he,show (1:ℝ)/2-1 = -(1/2) by norm_num,rpow_neg hr.le,
    ← sqrt_eq_rpow,first,Y,index,pow_succ]
  have h : x^q = x^(q-1)*x := by rw [← pow_succ,Nat.sub_add_cancel hq]
  rw [h]
  have hy := sqrt_pos.mpr hr
  rw [h] at hy
  field_simp

/-- The real beta substitution with its singular lower endpoint
handled by the monotone change of variables theorem. -/
theorem beta_substitute (a : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (betaDensity ((index a:ℝ)/q) (1/2)) volume 0 (s^q) ∧
      I a s = (1/(q:ℝ))*beta (s^q) ((index a:ℝ)/q) (1/2) := by
  let f := fun x : ℝ => x^q
  let f' := fun x : ℝ => (q:ℝ)*x^(q-1)
  let g := betaDensity ((index a:ℝ)/q) (1/2)
  have hq := level_pos a
  have hc : Continuous f := by unfold f; fun_prop
  have hd (x : ℝ) (_ : x ∈ Ioo (min 0 s) (max 0 s)) : HasDerivAt f (f' x) x := by
    simpa [f,f'] using! (hasDerivAt_id' x).pow q
  have hp : ∀ x ∈ Ioo (min 0 s) (max 0 s), 0 ≤ f' x := by
    rw [min_eq_left hs.1.le,max_eq_right hs.1.le]
    intro x hx
    have h := hx.1
    unfold f'
    positivity
  have he : EqOn (fun x => f' x • (g ∘ f) x) (fun x => (q:ℝ)*first a x) (uIoo 0 s) := by
    rw [uIoo_of_le hs.1.le]
    exact fun _ hx => beta_pull a ⟨hx.1,hx.2.trans hs.2⟩
  have hz : f 0 = 0 := zero_pow hq.ne'
  constructor
  · have h := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
      (g := g) hc.continuousOn hd hp).mp
      (((first_integrable a hs).const_mul (q:ℝ)).congr_uIoo he.symm)
    rwa [hz] at h
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := g) hc.continuousOn hd hp
  rw [intervalIntegral.integral_congr_uIoo he,hz,intervalIntegral.integral_const_mul] at h
  change I a s = 1/(q:ℝ)*(∫ x in 0..f s, g x)
  rw [← h,one_div,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hq.ne')]
  rfl


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
