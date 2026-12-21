module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreCorrection
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreParameter · v3.0.0

Differentiation under the complete Legendre integrals. The derivative
bounds come from compact rectangles inside the admissible parameter interval.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


open Filter Topology

/-- Differentiate the full angular integral when the parameter lies in
the open unit interval. Compact rectangles supply a local bound on the
derivative without any uniform estimate at m = 1. -/
theorem parameter_integral {f g : ℝ → ℝ → ℝ} (hm : m ∈ Ioo (0:ℝ) 1)
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, Continuous (f u))
    (hg : ContinuousOn (Function.uncurry g) (Ioo (0:ℝ) 1 ×ˢ univ))
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, ∀ a, HasDerivAt (fun v => f v a) (g u a) u) :
    HasDerivAt (fun u => ∫ a in 0..π/2, f u a)
      (∫ a in 0..π/2, g m a) m := by
  let S := Icc (m/2) ((1+m)/2)
  have hS : S ∈ 𝓝 m := Icc_mem_nhds (by linarith [hm.1]) (by linarith [hm.2])
  have hsub : S ⊆ Ioo (0:ℝ) 1 := by
    intro u hu
    exact ⟨by linarith [hu.1,hm.1],by linarith [hu.2,hm.2]⟩
  have hcomp : IsCompact (S ×ˢ uIcc (0:ℝ) (π/2)) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hsub (subset_univ _)))
  have hgm : Continuous (g m) := by
    have hc : Continuous (fun a : ℝ => (m,a)) := continuous_const.prodMk continuous_id
    have h := hg.comp (s := univ) hc.continuousOn (fun _ _ => ⟨hm,mem_univ _⟩)
    simp only [Function.comp_def,Function.uncurry_def,continuousOn_univ] at h
    exact h
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => B) (μ := volume)
    (a := 0) (b := π/2) hS
    (Filter.eventually_of_mem hS fun x hx => (hf x (hsub hx)).aestronglyMeasurable)
    ((hf m hm).intervalIntegrable ..) hgm.aestronglyMeasurable
    (ae_of_all _ fun a ha u hu => hB (u,a) ⟨hu,uIoc_subset_uIcc ha⟩)
    intervalIntegrable_const (ae_of_all _ fun a _ u hu => hd _ (hsub hu) a)).2

/-- The parameter derivative of the second-kind integrand. -/
def eDensity (m a : ℝ) : ℝ := -X a / (2 * D m a)

/-- The parameter derivative of the first-kind integrand. -/
def kDensity (m a : ℝ) : ℝ := X a / (2 * D m a ^ 3)

/-- Differentiation of the positive square root with respect to m. -/
theorem e_derivative (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (fun u => D u a) (eDensity m a) m := by
  have h := ((hasDerivAt_const m (1:ℝ)).sub ((hasDerivAt_id' m).mul_const (X a))).sqrt
    (one_sub_pos hm (X_mem a).2).ne'
  unfold eDensity D
  simpa only [Pi.sub_apply,zero_sub,one_mul] using! h

/-- Differentiation of its reciprocal with respect to m. -/
theorem k_derivative (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (fun u => (D u a)⁻¹) (kDensity m a) m := by
  convert (e_derivative hm a).inv (D_pos hm a).ne' using 1
  have h := D_pos hm a
  unfold kDensity eDensity
  field_simp

/-- Derivative under the integral for E. -/
theorem E_deriv_raw (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt E (∫ a in 0..π/2, eDensity m a) m := by
  have hg : ContinuousOn (Function.uncurry eDensity) (Ioo (0:ℝ) 1 ×ˢ univ) := by
    rw [Function.uncurry_def]
    unfold eDensity
    apply ContinuousOn.div
    · unfold X
      fun_prop
    · unfold D X
      fun_prop
    exact fun z hz => mul_ne_zero two_ne_zero (D_pos hz.1 _).ne'
  apply (parameter_integral (f := D) hm (fun u _ => D_cont u)
    hg (fun _ hu => e_derivative hu)).congr_of_eventuallyEq
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) (fun _ hu => E_eq hu)

/-- Derivative under the integral for K. -/
theorem K_deriv_raw (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt K (∫ a in 0..π/2, kDensity m a) m := by
  have hg : ContinuousOn (Function.uncurry kDensity) (Ioo (0:ℝ) 1 ×ˢ univ) := by
    rw [Function.uncurry_def]
    unfold kDensity
    apply ContinuousOn.div
    · unfold X
      fun_prop
    · unfold D X
      fun_prop
    exact fun z hz => mul_ne_zero two_ne_zero (pow_ne_zero _ (D_pos hz.1 _).ne')
  apply (parameter_integral (f := fun u a => (D u a)⁻¹) hm (fun _ hu => inv_D_cont hu)
    hg (fun _ hu => k_derivative hu)).congr_of_eventuallyEq
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) (fun _ hu => K_eq hu)


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
