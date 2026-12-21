module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreParameter
public import OddZeta.V3.LegendreHalfCycles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSystem · v3.0.0

The Picard–Fuchs equations and constancy of the period pairing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- The derivative density of E uses the difference of the two original integrands. -/
theorem eDensity_eq (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    eDensity m a = (D m a - (D m a)⁻¹) / (2*m) := by
  have hp := hm.1
  have hd := D_pos hm a
  rw [eDensity,← neg_sub,difference hm]
  field_simp

/-- The derivative density of K uses the same correction as on the
second segment, so its integral is known. -/
theorem kDensity_eq (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    kDensity m a = (m*(D m a)⁻¹ - correction m a) / (2*m*(1-m)) := by
  have hp := hm.1
  have hq := sub_pos.mpr hm.2
  have hd := D_pos hm a
  unfold kDensity correction
  field_simp
  ring_nf
  rw [D_sq hm,cos_sq']
  unfold X
  ring

/-- The differential equation for the second complete integral. -/
theorem E_deriv (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt E ((E m - K m) / (2*m)) m := by
  have h := E_deriv_raw hm
  simp_rw [eDensity_eq hm] at h
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((D_cont m).intervalIntegrable ..) ((inv_D_cont hm).intervalIntegrable ..),
    ← E_eq hm,← K_eq hm] at h
  exact h

/-- The differential equation for the first complete integral. -/
theorem K_deriv (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt K ((E m - (1-m)*K m) / (2*m*(1-m))) m := by
  have h := K_deriv_raw hm
  have hc : Continuous (fun a => m*(D m a)⁻¹) := continuous_const.mul (inv_D_cont hm)
  simp_rw [kDensity_eq hm] at h
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (hc.intervalIntegrable ..) ((correction_cont hm).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,← K_eq hm,correction_integral hm] at h
  rw [show E m - (1-m)*K m = m*K m - (K m - E m) by ring]
  exact h

/-- The real expression in Legendre's relation. -/
def pairing (m : ℝ) : ℝ := K m * E (1-m) - (K m - E m)*K (1-m)

/-- The two differential equations force the derivative of the
period pairing to vanish. -/
theorem pairing_deriv (hm : m ∈ Ioo (0:ℝ) 1) : HasDerivAt pairing 0 m := by
  have h₁ := K_deriv hm
  have h₂ := E_deriv hm
  have h₃ : HasDerivAt (fun t : ℝ => 1-t) (-1) m := by
    simpa using! (hasDerivAt_const m (1:ℝ)).sub (hasDerivAt_id' m)
  have he := (E_deriv (complement hm)).comp m h₃
  have hk := (K_deriv (complement hm)).comp m h₃
  unfold pairing
  convert (h₁.mul he).sub ((h₁.sub h₂).mul hk) using 1
  all_goals try rfl
  simp only [Pi.sub_apply,Function.comp_apply,sub_sub_cancel]
  have hp := hm.1
  have hq := (complement hm).1
  field_simp
  ring

/-- The period pairing is constant on the entire open parameter interval. -/
theorem pairing_eq (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    pairing m = pairing t := by
  have hs : uIcc t m ⊆ Ioo (0:ℝ) 1 := OrdConnected.uIcc_subset inferInstance ht hm
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := m)
    (f := pairing) (f' := fun _ => 0) (fun _ hx => pairing_deriv (hs hx))
    intervalIntegrable_const
  apply sub_eq_zero.mp
  simpa using h.symm


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
