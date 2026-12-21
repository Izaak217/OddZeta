module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreOval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreAddition · v3.0.0

Polynomial identities behind the addition formulas. The abscissa
and ordinate numerators satisfy the same differential system, and the
second primitive has an explicit rational correction term.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- Common denominator, strictly positive on the entire real oval. -/
def den (m a x : ℝ) : ℝ := 1-m*a*x

/-- Symmetric part of the numerator in the abscissa addition law. -/
def base (m a x : ℝ) : ℝ := x+a-2*(1+m)*a*x+m*a*x*(a+x)

/-- Full numerator for the abscissa addition law. -/
def topX (m a b x y : ℝ) : ℝ := base m a x + 2*y*b

/-- Coefficient in the ordinate addition law. -/
def factor (m a x : ℝ) : ℝ := poly' m a + m*a*x*(3-2*(1+m)*a+m*a^2)

/-- Full numerator for the ordinate addition law. -/
def topY (m a b x y : ℝ) : ℝ := y*factor m a x + b*factor m x a

/-- Polynomial rate of the numerator of the abscissa. -/
def rateX (m a b x y : ℝ) : ℝ :=
  2*y*(1-2*(1+m)*a+m*a*(a+2*x)) + 2*poly' m x*b

/-- Polynomial rate of the numerator of the ordinate. -/
def rateY (m a b x y : ℝ) : ℝ :=
  poly' m x*factor m a x + 2*y^2*m*a*(3-2*(1+m)*a+m*a^2) +
    2*y*b*(-2*(1+m)+6*m*x+m*a*(3-4*(1+m)*x+3*m*x^2))

/-- The proposed abscissa of the translated point. -/
def addX (m a b x y : ℝ) : ℝ := topX m a b x y / den m a x ^ 2

/-- The proposed ordinate of the translated point. -/
def addY (m a b x y : ℝ) : ℝ := topY m a b x y / den m a x ^ 3

/-- Polynomial identity for the first differential equation. -/
theorem identity_X (hy : y^2 = poly m x) (a b : ℝ) :
    rateX m a b x y*den m a x - 2*topX m a b x y*(-2*m*a*y) =
      2*topY m a b x y := by
  unfold rateX den topX topY base factor poly'
  ring_nf
  simp only [hy,poly]
  ring

/-- Polynomial identity for the second differential equation. -/
theorem identity_Y (hy : y^2 = poly m x) (hb : b^2 = poly m a) :
    rateY m a b x y*den m a x - 3*topY m a b x y*(-2*m*a*y) =
      den m a x ^ 4 - 2*(1+m)*topX m a b x y*den m a x ^ 2 +
        3*m*topX m a b x y ^ 2 := by
  unfold rateY den topX topY base factor poly'
  ring_nf
  simp only [hy,hb,poly]
  ring

/-- Algebraic correction in the second-kind addition theorem. -/
def correctionTerm (m a b x y : ℝ) : ℝ := m*(x*b+a*y)/den m a x

/-- Differential identity for the correction term. -/
theorem identity_second (hy : y^2 = poly m x) (a b : ℝ) :
    m*(2*y*b+a*poly' m x)*den m a x - m*(x*b+a*y)*(-2*m*a*y) =
      m*(topX m a b x y - x*den m a x ^ 2) := by
  unfold den topX base poly'
  ring_nf
  simp only [hy,poly]
  ring


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
