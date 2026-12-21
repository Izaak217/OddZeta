module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerBoundary
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerRectangle · v3.0.0

Integrate the regular mixed kernel on the rectangle by Fubini.
Both orientations extend to the axes continuously.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Half-open real rectangle used for positive-oriented integrals. -/
def rect (s t : ℝ) := Ioc 0 s ×ˢ Ioc 0 t

/-- Continuous kernels on the quarter-open square are integrable on
the rectangles with upper endpoints strictly less than one. -/
theorem rect_integrable {f : ℝ × ℝ → ℂ} (hf : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1,
    ContinuousAt f (x,y)) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn f (rect s t) (volume.prod volume) := by
  have hc : ContinuousOn f (Icc 0 s ×ˢ Icc 0 t) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact (hf x ⟨hx.1,hx.2.trans_lt hs.2⟩ y ⟨hy.1,hy.2.trans_lt ht.2⟩).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Mixed derivative integral in the second variable. -/
theorem mixed_integral (k : Slot q) (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ y in 0..t, mixed k x y) = smooth k x t - smooth k x 0 := by
  have hc : ContinuousOn (mixed k x) (uIcc 0 t) := by
    intro y hy
    have h := (mixed_cont k hx (interior ht hy)).comp
      (show ContinuousAt (fun z : ℝ => (x,z)) y by fun_prop)
    exact h.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hy => smooth_deriv k hx (interior ht hy)) hc.intervalIntegrable

/-- Fubini on the smooth kernel gives the exact correction from the
lower boundary. -/
theorem rect_integral (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ z in rect s t, mixed k z.1 z.2 ∂volume.prod volume) =
      remainder k s t - (correction q s:ℂ) := by
  have hi := rect_integrable (f := fun z => mixed k z.1 z.2)
    (fun _ hx _ hy => mixed_cont k hx hy) hs ht
  rw [← remainder_zero k hs,remainder,remainder,← intervalIntegral.integral_sub
    (smooth_integrable k hs ⟨ht.1.le,ht.2⟩) (smooth_integrable k hs (by simp))]
  rw [rect,setIntegral_prod _ hi,← intervalIntegral.integral_of_le hs.1.le]
  apply intervalIntegral.integral_congr
  intro x hx
  change (∫ y in Ioc 0 t, mixed k x y) = _
  rw [← intervalIntegral.integral_of_le ht.1.le]
  exact mixed_integral k (interior hs hx) ht

/-- Fubini with the opposite ordering gives the correction from the
left boundary. -/
theorem rect_reverse (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ z in rect s t, mixed (opposite k) z.2 z.1 ∂volume.prod volume) =
      remainder (opposite k) t s - (correction q t:ℂ) := by
  rw [← rect_integral (opposite k) ht hs]
  exact setIntegral_prod_swap (Ioc 0 t) (Ioc 0 s) (Function.uncurry (mixed (opposite k)))

/-- The reflected integrand is integrable on the same rectangle. -/
theorem rect_reverse_integrable (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun z => mixed (opposite k) z.2 z.1) (rect s t) (volume.prod volume) := by
  apply rect_integrable _ hs ht
  intro x hx y hy
  exact (mixed_cont (opposite k) hy hx).comp (f := Prod.swap) (x := (x,y))
    continuous_swap.continuousAt


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
