module

import Batteries.Tactic.Lint
public import OddZeta.CurvePeriods
public import OddZeta.WitnessCount
public import OddZeta.LocalApplications
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLoop · v3.0.0

An ordinary loop based at an algebraic point of the closed unit disk,
away from zero and one. The auxiliary smooth cutoff changes nothing
near the parameter segment and avoids the punctures on the full real line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

/-- Extend the identity near the unit interval to a smooth map with
range in any chosen open neighborhood of that interval. -/
theorem extend_segment {U : Set ℝ} (ho : IsOpen U) (hu : Set.Icc (0:ℝ) 1 ⊆ U) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ t, f t ∈ U) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, f =ᶠ[𝓝 t] id := by
  obtain ⟨a,ha,h₀⟩ := Metric.isOpen_iff.mp ho 0 (hu ⟨le_rfl,zero_le_one⟩)
  obtain ⟨b,hb,h₁⟩ := Metric.isOpen_iff.mp ho 1 (hu ⟨zero_le_one,le_rfl⟩)
  let R := 1/2 + min a b
  have hr : 1/2 < R := lt_add_of_pos_right _ (lt_min ha hb)
  obtain ⟨r,hr₀,hr₁⟩ := exists_between hr
  let B : ContDiffBump (1/2 : ℝ) := ⟨r,R,by linarith,hr₁⟩
  let f := fun t : ℝ => 1/2 + B t * (t-1/2)
  refine ⟨f,contDiff_const.add (B.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro t
    have ht : |f t - 1/2| < R := by
      by_cases h : dist t (1/2) < R
      · rw [Real.dist_eq] at h
        unfold f
        rw [add_sub_cancel_left,abs_mul,abs_of_nonneg B.nonneg]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) B.le_one) h
      · unfold f
        rw [B.zero_of_le_dist (le_of_not_gt h),zero_mul,add_zero,sub_self,abs_zero]
        linarith
    have hl := (abs_lt.mp ht).1
    have hh := (abs_lt.mp ht).2
    unfold R at hl hh
    rcases lt_or_ge (f t) 0 with h|h
    · apply h₀
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg h]
      linarith only [hl,min_le_left a b]
    rcases lt_or_ge 1 (f t) with h'|h'
    · apply h₁
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr h')]
      linarith only [hh,min_le_right a b]
    exact hu ⟨h,h'⟩
  · intro t ht
    have h : t ∈ Metric.ball (1/2:ℝ) B.rIn := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change -r < _ ∧ _ < r
      constructor <;> linarith only [ht.1,ht.2,hr₀]
    filter_upwards [B.eventuallyEq_one_of_mem_ball h] with u he
    change B u = 1 at he
    simp only [f,he,one_mul,add_sub_cancel,id_eq]

namespace Polylog

/-- Conditions on the actual base point. No independence or approximation
assumption enters the loop formula. -/
structure Point (x : ℂ) : Prop where
  /-- Algebraic endpoint. -/
  alg : x ∈ AlgNumbers
  /-- The point zero is a puncture. -/
  zero : x ≠ 0
  /-- The point one is a puncture. -/
  one : x ≠ 1
  /-- A point of the closed disk is allowed. -/
  disk : ‖x‖ ≤ 1

variable {x : ℂ}

/-- The loop x exp(w) avoids the point one on the full segment. -/
theorem Point.avoid (h : Point x) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    -x * z t ≠ 1 := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · simpa [← h₀] using h.one
  rcases ht.2.eq_or_lt with h₁|h₁
  · simpa [h₁] using h.one
  have hs : ‖-x * z t‖ < 1 := by
    rw [norm_mul,norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.disk)
      (norm_z_lt_one ⟨h₀,h₁⟩)
  exact fun he => (ne_of_lt hs) (by rw [he,norm_one])

/-- A genuine trace of the twice-punctured line agrees with the prescribed
path on a neighborhood of every parameter in the integration segment. -/
theorem Point.trace_exists (h : Point x) :
    ∃ c : Trace, ∀ t ∈ Set.Icc (0:ℝ) 1, c.point =ᶠ[𝓝 t] fun u => -x * z u := by
  let U := {t : ℝ | -x * z t ≠ 1}
  have ho : IsOpen U := isOpen_ne_fun (continuous_const.mul z_cont) continuous_const
  obtain ⟨f,hf,hU,he⟩ := extend_segment ho (fun _ ht => h.avoid ht)
  let c : Trace := {
    point := fun t => -x * z (f t)
    ne_zero := fun t => mul_ne_zero (neg_ne_zero.mpr h.zero) (z_ne_zero _)
    ne_one := hU
    smooth := contDiff_const.mul (z_smooth.comp hf)
    left := by
      have : f 0 = 0 := (he 0 ⟨le_rfl,zero_le_one⟩).eq_of_nhds
      simpa only [this,z_zero,mul_neg_one,neg_neg] using h.alg
    right := by
      have : f 1 = 1 := (he 1 ⟨zero_le_one,le_rfl⟩).eq_of_nhds
      simpa only [this,z_one,mul_neg_one,neg_neg] using h.alg }
  refine ⟨c,fun t ht => ?_⟩
  filter_upwards [he t ht] with u hu
  exact congrArg (fun y => -x * z y) hu

/-- Fix one of these globally smooth extensions. -/
def Point.trace (h : Point x) : Trace := Classical.choose h.trace_exists

/-- The chosen extension does not affect any integral or derivative on the segment. -/
theorem Point.trace_eq (h : Point x) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    h.trace.point =ᶠ[𝓝 t] fun u => -x * z u :=
  Classical.choose_spec h.trace_exists t ht

/-- Strict norm decay in the open segment, even on the unit-circle boundary. -/
theorem Point.interior (h : Point x) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ‖h.trace.point t‖ < 1 := by
  rw [(h.trace_eq (Set.Ioo_subset_Icc_self ht)).eq_of_nhds,norm_mul,norm_neg]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.disk) (norm_z_lt_one ht)

/-- Logarithmic derivative of the chosen trace. -/
theorem Point.derivative (h : Point x) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    deriv h.trace.point t = h.trace.point t * dw t := by
  rw [(h.trace_eq ht).deriv_eq,(h.trace_eq ht).eq_of_nhds,
    ((z_hasDeriv t).const_mul (-x)).deriv,mul_assoc]

end Polylog

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
