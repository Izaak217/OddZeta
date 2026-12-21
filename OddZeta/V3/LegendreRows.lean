module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreRelation
public import OddZeta.V3.LegendreSymmetry
public import OddZeta.V3.EllipticRegular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreRows · v3.0.0

The actual comparison rows, the Tate determinant and the third-kind normalization.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Matrix by columns in the convention of the arithmetic action.
Both second entries are integrals on the actual negative imaginary sheet. -/
def periodMatrix (m : ℝ) : Elliptic.Mat ℂ :=
  (((K m:ℂ),∫ x in 1..m⁻¹, 1 / (2*imaginaryY m x)),
   ((E m:ℂ),∫ x in 1..m⁻¹, (1-(m:ℂ)*x) * (1 / (2*imaginaryY m x))))

/-- Explicit entries for the fixed orientation. -/
theorem periodMatrix_eq (hm : m ∈ Ioo (0:ℝ) 1) :
    periodMatrix m =
      (((K m:ℂ),Complex.I*(K (1-m):ℂ)),
       ((E m:ℂ),Complex.I*((K (1-m):ℂ)-E (1-m)))) := by
  rw [periodMatrix,(second_half hm).1,(second_half hm).2]

/-- The determinant for these unscaled periods is exactly −iπ/2. -/
theorem determinant (hm : m ∈ Ioo (0:ℝ) 1) :
    Elliptic.det (periodMatrix m) = -Complex.I*(π:ℂ)/2 := by
  have h := congrArg Complex.ofReal (legendre_relation hm)
  push_cast at h
  rw [periodMatrix_eq hm,Elliptic.det]
  dsimp only
  linear_combination -Complex.I * h

/-- Equivalently the determinant is a fixed rational multiple of the Tate period. -/
theorem determinant_tate (hm : m ∈ Ioo (0:ℝ) 1) :
    Elliptic.det (periodMatrix m) = (-1/4:ℂ) * (2*(π:ℂ)*Complex.I) := by
  rw [determinant hm]
  ring

/-- The two marked rows are independent. -/
theorem determinant_ne_zero (hm : m ∈ Ioo (0:ℝ) 1) :
    Elliptic.det (periodMatrix m) ≠ 0 := by
  rw [determinant hm]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr pi_ne_zero)) two_ne_zero

/-- The normalized third-kind differential on the original real path. -/
def xi (m t x : ℝ) : ℝ := (2*y m t/t)*third m t x

/-- The actual normalized third-kind path integral. -/
def normalized (m s t : ℝ) : ℝ := ∫ x in 0..s, xi m t x

/-- No endpoint singularity was discarded in passing to the normalized row. -/
theorem normalized_eq (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (xi m t) volume 0 s ∧ normalized m s t = 2*A m t*P m s t := by
  refine ⟨(P_eq hm hs ht).1.const_mul _,?_⟩
  unfold normalized xi A P
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
