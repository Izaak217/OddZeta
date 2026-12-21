module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerPath · v3.0.0

Absence of path poles, control of the logarithm branch and
integrability of the actual Euler integrands.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- A real rotation in this list must equal −1. We do not need to
exclude this harmless case by assuming oddness. -/
theorem real_root (k : Slot q) (hr : (root k).im = 0) : (root k).re = -1 := by
  have hn := Complex.normSq_eq_norm_sq (root k)
  rw [Complex.norm_eq_one_of_pow_eq_one (root_pow k) (level_pos k).ne',
    Complex.normSq_apply,hr] at hn
  have hsq : (root k).re ^ 2 = (1:ℝ)^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp|hp
  · exact False.elim (root_ne_one k (Complex.ext hp hr))
  exact hp

/-- The translated segment never reaches the principal logarithm cut. -/
theorem slit (k : Slot q) (ht : 0 ≤ t) (hp : 0 < x+t) :
    (x:ℂ)-root k*t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : (root k).im = 0
  · left
    simpa [Complex.mul_re,real_root k h] using hp
  rcases ht.eq_or_lt with rfl|ht
  · left
    simpa using hp
  right
  simp [Complex.mul_im,h,ht.ne']

/-- In particular neither endpoint of a real path collides with a rotated pole. -/
theorem no_pole (k : Slot q) (hx : 0 ≤ x) (ht : 0 < t) :
    (x:ℂ)-root k*t ≠ 0 :=
  Complex.slitPlane_ne_zero (slit k ht.le (add_pos_of_nonneg_of_pos hx ht))

/-- Every compact-coordinate integral is an actual interval integral
with continuous integrand. -/
theorem first_integrable (a : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (first a) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_id.pow _).div (Y_cont q).continuousOn
    (fun _ hx => (Y_pos (level_pos a) (interior hs hx)).ne')

/-- Every rotated-pole integral has a continuous integrand on its
whole path, also for equal arguments. -/
theorem polar_integrable (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    IntervalIntegrable (polar k t) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div
  · exact ((Complex.continuous_ofReal.sub continuous_const).mul
      (Complex.continuous_ofReal.comp (Y_cont q))).continuousOn
  exact fun _ hx => mul_ne_zero (no_pole k (interior hs hx).1 ht)
    (Complex.ofReal_ne_zero.mpr (Y_pos (level_pos k) (interior hs hx)).ne')

/-- The elementary pole part after subtracting the smooth divided difference. -/
def basic (k : Slot q) (t x : ℝ) : ℂ := 1/((x:ℂ)-root k*t)

/-- Integrability of the elementary pole part. -/
theorem basic_integrable (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    IntervalIntegrable (basic k t) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (Complex.continuous_ofReal.sub continuous_const).continuousOn
    (fun _ hx => no_pole k (interior hs hx).1 ht)


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
