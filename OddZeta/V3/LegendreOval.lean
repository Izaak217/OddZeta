module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreWinding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreOval · v3.0.0

Global real coordinates, polynomial differential equations and
simultaneous return periods of the bounded oval.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- Abscissa along the bounded oval in Abel parameter. -/
def absc (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) : ℝ := X (amp hm u)

/-- Signed ordinate along the same oval. -/
def ord (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) : ℝ := Y m (amp hm u)

/-- Second-kind primitive in the Abel parameter. -/
def second (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) : ℝ := W m (amp hm u)

/-- The parameterization stays on the bounded component. -/
theorem absc_mem (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    absc hm u ∈ Icc (0:ℝ) 1 := X_mem _

/-- The actual cubic equation holds on the whole real parameter line. -/
theorem ord_sq (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    ord hm u ^ 2 = poly m (absc hm u) := Y_sq hm _

/-- First equation of the real elliptic flow. -/
theorem absc_deriv (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (absc hm) (2*ord hm u) u := by
  convert (X_deriv (amp hm u)).comp u (amp_deriv hm u) using 1
  · rfl
  unfold ord X' Y
  ring

/-- Second equation of the real elliptic flow. -/
theorem ord_deriv (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (ord hm) (poly' m (absc hm u)) u := by
  have h := (Y_deriv hm (amp hm u)).comp u (amp_deriv hm u)
  rw [div_mul_cancel₀ _ (D_pos hm _).ne'] at h
  exact h

/-- Derivative of the second primitive in the Abel parameter. -/
theorem second_deriv (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (second hm) (1-m*absc hm u) u := by
  have h := (W_deriv hm (amp hm u)).comp u (amp_deriv hm u)
  rw [← sq,D_sq hm] at h
  exact h

/-- The Abel parameter begins at the marked point. -/
theorem at_zero (hm : m ∈ Ioo (0:ℝ) 1) :
    absc hm 0 = 0 ∧ ord hm 0 = 0 ∧ second hm 0 = 0 := by
  have h : amp hm 0 = 0 := by simpa [U] using amp_U hm 0
  simp [absc,ord,second,h,X,Y,W]

/-- At the actual first-kind integral the abscissa, positive ordinate
and second-kind integral all have their prescribed values. -/
theorem at_F (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    absc hm (F m t) = t ∧ ord hm (F m t) = Forms.y m t ∧ second hm (F m t) = G m t := by
  rw [absc,ord,second,amp_F hm ht,X_angle ht,← y_X hm (angle_mem _),X_angle ht]
  exact ⟨rfl,rfl,(G_eq hm ht).2.symm⟩

/-- All returns to the marked point have simultaneous integral winding
numbers for the first and second kinds. -/
theorem return_period (hm : m ∈ Ioo (0:ℝ) 1) (hu : absc hm u = 0) :
    ∃ n : ℤ, u = n*(2*K m) ∧ second hm u = n*(2*E m) := by
  have hs : sin (amp hm u) = 0 := sq_eq_zero_iff.mp hu
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp hs
  refine ⟨n,?_,?_⟩
  · calc
      u = U m (amp hm u) := (U_amp hm u).symm
      _ = _ := by rw [← hn,U_period hm]
  rw [second,← hn,W_period hm]


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
