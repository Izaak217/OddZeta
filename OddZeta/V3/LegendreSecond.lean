module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreTranslate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSecond · v3.0.0

The second-kind addition law on the whole real oval, with the
explicit algebraic error term.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- The rational correction has the exact difference of the translated
and original second-kind rates. -/
theorem correction_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a b u : ℝ)
    (ha : a ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => correctionTerm m a b (absc hm t) (ord hm t))
      (m*(addX m a b (absc hm u) (ord hm u)-absc hm u)) u := by
  have hd := den_pos hm ha u
  have h := ((((absc_deriv hm u).mul_const b).add
    ((ord_deriv hm u).const_mul a)).const_mul m).div (den_deriv hm a u) hd.ne'
  simp only [Pi.add_apply] at h
  rw [identity_second (ord_sq hm u)] at h
  convert h using 1
  · rfl
  unfold addX
  field_simp

/-- Explicit second-kind addition, with a rational error in the
coordinates of the two given points. -/
theorem second_add (hm : m ∈ Ioo (0:ℝ) 1) (u v : ℝ) :
    second hm (u+v) = second hm u + second hm v -
      correctionTerm m (absc hm v) (ord hm v) (absc hm u) (ord hm u) := by
  let C := fun r => correctionTerm m (absc hm v) (ord hm v) (absc hm r) (ord hm r)
  have hd (r : ℝ) : HasDerivAt (fun t => second hm (t+v)-second hm t+C t) 0 r := by
    have h₁ : HasDerivAt (fun t => second hm (t+v)) (1-m*absc hm (r+v)) r := by
      simpa using! (second_deriv hm (r+v)).comp r ((hasDerivAt_id' r).add_const v)
    have h₂ := ((h₁.sub (second_deriv hm r)).add
      (correction_deriv hm _ (ord hm v) r (absc_mem hm v)))
    rw [(addition hm r v).1] at h₂
    convert h₂ using 1
    ring
  have he := constant hd u 0
  have hz : C 0 = 0 := by simp [C,correctionTerm,(at_zero hm).1,(at_zero hm).2.1]
  rw [zero_add,(at_zero hm).2.2,hz,sub_zero,add_zero] at he
  change second hm (u+v) = second hm u + second hm v - C u
  linarith


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
