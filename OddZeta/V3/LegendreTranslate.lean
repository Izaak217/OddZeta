module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFlow
public import OddZeta.V3.LegendreRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreTranslate · v3.0.0

The rational translates agree with addition of the real Abel
parameter everywhere by uniqueness, even at branch points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- Differentiating a quotient with a positive integral power in the
denominator. -/
theorem ratio_deriv {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' u)
    (hg : HasDerivAt g g' u) (h : g u ≠ 0) (k : ℕ) :
    HasDerivAt (fun t => f t / g t ^ (k+1))
      ((f'*g u - (k+1:ℝ)*f u*g') / g u ^ (k+2)) u := by
  convert hf.div (hg.pow (k+1)) (pow_ne_zero _ h) using 1
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  simp only [pow_succ]
  field_simp

/-- The rational translate satisfies the first elliptic differential
equation on the entire oval. -/
theorem addX_deriv (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (b u : ℝ) :
    HasDerivAt (fun t => addX m a b (absc hm t) (ord hm t))
      (2*addY m a b (absc hm u) (ord hm u)) u := by
  have h := ratio_deriv (topX_deriv hm a b u) (den_deriv hm a u) (den_pos hm ha u).ne' 1
  norm_num only at h
  rw [identity_X (ord_sq hm u),mul_div_assoc] at h
  exact h

/-- The rational translate satisfies the second elliptic differential
equation on the entire oval. -/
theorem addY_deriv (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b^2 = poly m a) (u : ℝ) :
    HasDerivAt (fun t => addY m a b (absc hm t) (ord hm t))
      (poly' m (addX m a b (absc hm u) (ord hm u))) u := by
  have h := ratio_deriv (topY_deriv hm a b u) (den_deriv hm a u) (den_pos hm ha u).ne' 2
  norm_num only at h
  rw [identity_Y (ord_sq hm u) hb] at h
  convert h using 1
  · rfl
  have hd := den_pos hm ha u
  unfold poly' addX
  field_simp

/-- The rational abscissa and ordinate identities hold for every pair
of real parameters, including coincidences and branch points. -/
theorem addition (hm : m ∈ Ioo (0:ℝ) 1) (u v : ℝ) :
    absc hm (u+v) = addX m (absc hm v) (ord hm v) (absc hm u) (ord hm u) ∧
    ord hm (u+v) = addY m (absc hm v) (ord hm v) (absc hm u) (ord hm u) := by
  apply translate hm v (addX_deriv hm (absc_mem hm v) (ord hm v))
    (addY_deriv hm (absc_mem hm v) (ord_sq hm v))
  · simp [addX,topX,den,base,(at_zero hm).1,(at_zero hm).2.1]
  simp [addY,topY,den,factor,poly',(at_zero hm).1,(at_zero hm).2.1]


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
