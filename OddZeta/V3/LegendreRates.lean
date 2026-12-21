module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreAddition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreRates · v3.0.0

Rates of the polynomial numerators of the real addition formula.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- The common denominator does not vanish for any real parameter. -/
theorem den_pos (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (u : ℝ) :
    0 < den m a (absc hm u) := third_pos hm ha (absc_mem hm u)

/-- Its rate of change along the oval. -/
theorem den_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a u : ℝ) :
    HasDerivAt (fun t => den m a (absc hm t)) (-2*m*a*ord hm u) u := by
  unfold den
  convert (hasDerivAt_const u (1:ℝ)).sub ((absc_deriv hm u).const_mul (m*a)) using 1
  ring

/-- The rate of the abscissa numerator. -/
theorem topX_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a b u : ℝ) :
    HasDerivAt (fun t => topX m a b (absc hm t) (ord hm t))
      (rateX m a b (absc hm u) (ord hm u)) u := by
  have h := absc_deriv hm u
  have h₁ := ((h.add_const a).sub (h.const_mul (2*(1+m)*a))).add
    ((h.const_mul (m*a)).mul (h.const_add a))
  have h₂ := ((ord_deriv hm u).const_mul 2).mul_const b
  unfold topX base rateX
  convert h₁.add h₂ using 1
  ring

/-- The rate of the coefficient that depends linearly on the variable
abscissa. -/
theorem factor_left (hm : m ∈ Ioo (0:ℝ) 1) (a u : ℝ) :
    HasDerivAt (fun t => factor m a (absc hm t))
      (2*ord hm u*m*a*(3-2*(1+m)*a+m*a^2)) u := by
  unfold factor
  convert (((absc_deriv hm u).const_mul (m*a)).mul_const
    (3-2*(1+m)*a+m*a^2)).const_add (poly' m a) using 1
  ring

/-- Rate of the coefficient that depends cubically on the variable
abscissa. -/
theorem factor_right (hm : m ∈ Ioo (0:ℝ) 1) (a u : ℝ) :
    HasDerivAt (fun t => factor m (absc hm t) a)
      (2*ord hm u*(-2*(1+m)+6*m*absc hm u+
        m*a*(3-4*(1+m)*absc hm u+3*m*(absc hm u)^2))) u := by
  have h := absc_deriv hm u
  have h₁ := ((hasDerivAt_const u (1:ℝ)).sub (h.const_mul (2*(1+m)))).add
    ((h.pow 2).const_mul (3*m))
  have h₂ := ((hasDerivAt_const u (3:ℝ)).sub (h.const_mul (2*(1+m)))).add
    ((h.pow 2).const_mul m)
  unfold factor poly'
  convert h₁.add (((h.const_mul m).mul_const a).mul h₂) using 1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply]
  ring

/-- Rate of the ordinate numerator. -/
theorem topY_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a b u : ℝ) :
    HasDerivAt (fun t => topY m a b (absc hm t) (ord hm t))
      (rateY m a b (absc hm u) (ord hm u)) u := by
  unfold topY rateY
  convert ((ord_deriv hm u).mul (factor_left hm a u)).add
    ((factor_right hm a u).const_mul b) using 1
  ring


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
