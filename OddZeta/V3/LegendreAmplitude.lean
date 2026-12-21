module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreBounds
public import OddZeta.V3.LegendreDifferentials
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreAmplitude · v3.0.0

A global real Abel parameter and its inverse amplitude on the
bounded oval. These serve to treat dependent path endpoints.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- The real Abel parameter as a function of a real angle. -/
def U (m a : ℝ) : ℝ := ∫ t in 0..a, (D m t)⁻¹

/-- Second-kind integral in the same chart. -/
def W (m a : ℝ) : ℝ := ∫ t in 0..a, D m t

/-- The parameter derivative on the whole line. -/
theorem U_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) : HasDerivAt (U m) (D m a)⁻¹ a :=
  intervalIntegral.integral_hasDerivAt_right ((inv_D_cont hm).intervalIntegrable ..)
    (inv_D_cont hm).stronglyMeasurable.stronglyMeasurableAtFilter (inv_D_cont hm).continuousAt

/-- The second-kind derivative on the whole line. -/
theorem W_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) : HasDerivAt (W m) (D m a) a := by
  have hc : Continuous (D m) := continuous_iff_continuousAt.mpr
    (fun x => (D_deriv hm x).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Strict monotonicity of the global parameter. -/
theorem U_strict (hm : m ∈ Ioo (0:ℝ) 1) : StrictMono (U m) := by
  apply strictMono_of_deriv_pos
  intro a
  rw [(U_deriv hm a).deriv]
  exact inv_pos.mpr (D_pos hm _)

/-- The parameter grows at least as fast as the angle on both rays. -/
theorem U_surjective (hm : m ∈ Ioo (0:ℝ) 1) : Function.Surjective (U m) := by
  have hd (a : ℝ) : HasDerivAt (fun t => U m t - t) ((D m a)⁻¹-1) a :=
    (U_deriv hm a).sub (hasDerivAt_id' a)
  have ha : Monotone (fun t => U m t - t) := by
    apply monotone_of_deriv_nonneg (fun a => (hd a).differentiableAt)
    intro a
    rw [(hd a).deriv]
    exact sub_nonneg.mpr ((one_le_inv₀ (D_pos hm a)).mpr (D_bounds hm a).2)
  have hc : Continuous (U m) := continuous_iff_continuousAt.mpr
    (fun x => (U_deriv hm x).continuousAt)
  have hz : U m 0 = 0 := by simp [U]
  apply hc.surjective
  · apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [hz] using ha ht
  apply tendsto_atBot_mono' _ _ tendsto_id
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  simpa [hz] using ha ht

/-- The inverse amplitude is single-valued on the whole real line. -/
def amp (hm : m ∈ Ioo (0:ℝ) 1) : ℝ ≃o ℝ :=
  ((U_strict hm).orderIsoOfSurjective _ (U_surjective hm)).symm

/-- Applying the parameter to its inverse amplitude. -/
theorem U_amp (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) : U m (amp hm u) = u :=
  (amp hm).symm_apply_apply u

/-- Applying the inverse amplitude to the parameter. -/
theorem amp_U (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) : amp hm (U m a) = a :=
  (amp hm).apply_symm_apply a

/-- The amplitude derivative is the positive angular square root. -/
theorem amp_deriv (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (amp hm) (D m (amp hm u)) u := by
  have h := (U_deriv hm (amp hm u)).of_local_left_inverse
    (amp hm).continuous.continuousAt (inv_ne_zero (D_pos hm _).ne')
    (Eventually.of_forall (U_amp hm))
  rwa [inv_inv] at h

/-- At an interior or boundary point this global inverse agrees with
the principal real amplitude. -/
theorem amp_F (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    amp hm (F m t) = angle t := by
  rw [(F_eq hm ht).2]
  exact amp_U hm _


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
