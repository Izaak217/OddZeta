module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuinticClasses
public import OddZeta.V3.LegendreLogBridgeTower

/-! # OddZeta.V3.LegendreQuinticReading · v3.0.4

Apply the existing logarithmic comparison only after the unconditional
calculation in the formal quotient. The distinction is explicit in the
hypotheses of each assertion about transcendence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Forms.Quarter

variable {a : ℝ} {E : IntermediateField ℚ ℂ}

/-- The normalized pole logarithm is independent over any coefficient
tower satisfying the logarithmic comparison and the tower conditions. -/
theorem quintic_log_transcendental (h : Tower E) (c : Comparison)
    (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    Transcendental E ((Real.log (quinticArgument a) : ℂ) / 4) := by
  let L := quarterPole (1/(2*a))
  have hi : LinearIndependent AlgNumbers (prior.mkQ ∘ fun _ : Unit ↦ L) :=
    LinearIndependent.of_subsingleton () (quarterPole_quintic_ne ha hp)
  rw [← read_quarterPole_quintic ha hp]
  exact (h.independent c hi).transcendental ()

/-- The same conditional transcendence statement in the original
first- and third-kind integral coordinates. -/
theorem quintic_difference_transcendental (h : Tower E) (c : Comparison)
    (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    Transcendental E
      ((d (1/3)*Forms.P (1/3) (1/(2*a)) (t (1/3)) -
        (1+d (1/3))/2 * Forms.F (1/3) (1/(2*a)) : ℝ) : ℂ) := by
  rw [← read_quarterPole_integral ha hp, read_quarterPole_quintic ha hp]
  exact quintic_log_transcendental h c ha hp

end OddZeta.V3.Legendre.LogBridge

#lint+ docBlameThm
