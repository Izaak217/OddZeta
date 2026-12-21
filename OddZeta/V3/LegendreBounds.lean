module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreHalfCycles
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreBounds · v3.0.0

Elementary endpoint bounds for the period pairing. They isolate
the complementary first integral whose divergence is harmless here.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Uniform bounds on the angular square root. -/
theorem D_bounds (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    √(1-m) ≤ D m a ∧ D m a ≤ 1 := by
  constructor
  · apply sqrt_le_sqrt
    exact sub_le_sub_left (by simpa using mul_le_mul_of_nonneg_left (X_mem a).2 hm.1.le) _
  apply le_of_sq_le_sq _ zero_le_one
  rw [D_sq hm,one_pow]
  exact sub_le_self _ (mul_nonneg hm.1.le (X_mem a).1)

/-- K has a sharp elementary lower bound and a sufficient bound near one. -/
theorem K_bounds (hm : m ∈ Ioo (0:ℝ) 1) :
    π/2 ≤ K m ∧ K m ≤ π/2 * (√(1-m))⁻¹ := by
  have hi := (inv_D_cont hm).intervalIntegrable (μ := volume) 0 (π/2)
  have ha : (0:ℝ) ≤ π/2 := by positivity
  rw [K_eq hm]
  constructor
  · have h := intervalIntegral.integral_mono_on (f := fun _ => (1:ℝ)) ha
      intervalIntegrable_const hi (fun a _ => (one_le_inv₀ (D_pos hm a)).mpr (D_bounds hm a).2)
    simpa using h
  have h := intervalIntegral.integral_mono_on (g := fun _ => (√(1-m))⁻¹) ha hi
    intervalIntegrable_const
    (fun a _ => inv_anti₀ (sqrt_pos.mpr (sub_pos.mpr hm.2)) (D_bounds hm a).1)
  simpa [smul_eq_mul] using h

/-- The complete first integral never vanishes. -/
theorem K_pos (hm : m ∈ Ioo (0:ℝ) 1) : 0 < K m :=
  lt_of_lt_of_le (by positivity) (K_bounds hm).1

/-- The factor multiplying the divergent complementary K vanishes
at least linearly as m approaches zero. -/
theorem gap_bounds (hm : m ∈ Ioo (0:ℝ) 1) : 0 ≤ K m - E m ∧ K m - E m ≤ m*K m := by
  have hi := (inv_D_cont hm).intervalIntegrable (μ := volume) 0 (π/2)
  have hj := (D_cont m).intervalIntegrable (μ := volume) 0 (π/2)
  have ha : (0:ℝ) ≤ π/2 := by positivity
  rw [K_eq hm,E_eq hm]
  constructor
  · apply sub_nonneg.mpr
    exact intervalIntegral.integral_mono_on ha hj hi (fun a _ =>
      (D_bounds hm a).2.trans ((one_le_inv₀ (D_pos hm a)).mpr (D_bounds hm a).2))
  rw [← intervalIntegral.integral_sub hi hj,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ha (hi.sub hj) (hi.const_mul _)
  intro a _
  rw [difference hm]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (D_pos hm a).le)
  simpa using mul_le_mul_of_nonneg_left (X_mem a).2 hm.1.le

/-- Bounds near the complementary endpoint, using the first quadrant. -/
theorem D_complement_bounds (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) (π/2)) :
    cos a ≤ D (1-m) a ∧ D (1-m) a ≤ cos a + √m := by
  have hc := cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have hs : D (1-m) a ^ 2 = cos a ^ 2 + m * X a := by
    rw [D_sq (complement hm),cos_sq',X]
    ring
  constructor
  · apply le_of_sq_le_sq _ (D_pos (complement hm) a).le
    rw [hs]
    exact le_add_of_nonneg_right (mul_nonneg hm.1.le (X_mem a).1)
  apply le_of_sq_le_sq _ (add_nonneg hc (sqrt_nonneg _))
  rw [hs,add_sq,sq_sqrt hm.1.le]
  have hu := mul_le_mul_of_nonneg_left (X_mem a).2 hm.1.le
  have hh := mul_nonneg hc (sqrt_nonneg m)
  linarith

/-- E(1−m) tends to one with an explicit square-root bound. -/
theorem E_complement_bounds (hm : m ∈ Ioo (0:ℝ) 1) :
    1 ≤ E (1-m) ∧ E (1-m) ≤ 1 + (π/2)*√m := by
  have hi := (D_cont (1-m)).intervalIntegrable (μ := volume) 0 (π/2)
  have hj := continuous_cos.intervalIntegrable (μ := volume) 0 (π/2)
  have ha : (0:ℝ) ≤ π/2 := by positivity
  rw [E_eq (complement hm)]
  constructor
  · have h := intervalIntegral.integral_mono_on ha hj hi
      (fun _ h => (D_complement_bounds hm h).1)
    simpa using h
  have h := intervalIntegral.integral_mono_on
    (g := fun a => cos a + √m) ha hi (hj.add intervalIntegrable_const)
    (fun _ h => (D_complement_bounds hm h).2)
  rw [intervalIntegral.integral_add hj intervalIntegrable_const] at h
  simpa [smul_eq_mul] using h


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
