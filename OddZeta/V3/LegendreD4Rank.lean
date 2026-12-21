module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreD4
public import OddZeta.V3.LegendreLogBridgeMain
public import OddZeta.V3.LegendreQuinticReading

/-! # Logarithmic rank over the numerical coefficient field D4, v3.0.8 -/

@[expose] public section
noncomputable section
namespace OddZeta.V3.Legendre.LogBridge

open Lerch Beta Third Third.Dependent Forms.Abel
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable [Fintype I] [∀ i, LinearOrder (J i)]

/-- Formula (8.9) over D4, for any finite list of actual third-kind values. -/
theorem selectedD4 (g : Differential s) (h : Presentations) (t : Comparison)
    (data : Tests s D4 (chosen g).w) {U : Type} [Fintype U] (b : U → Square J) :
    Algebra.trdeg (ordinaryBase D4 D) (generated (ordinaryBase D4 D) (value D ∘ b)) =
      ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (formalRow g ∘ b)))) :=
  selected g (towerD4 h) t data b

/-- Formula (8.10) over D4, using the common logarithmic quotient. -/
theorem fullD4 (g : Differential s) (h : Presentations) (t : Comparison)
    (data : Tests s D4 (chosen g).w) :
    Algebra.trdeg (ordinaryBase D4 D) (generated (ordinaryBase D4 D) (value D)) =
      ↑((∑ i, Nat.choose (pointRank (D.hm i) (D.t i) + 1) 2) +
        Module.finrank AlgNumbers (Submodule.span AlgNumbers
          (Set.range (prior.mkQ ∘ poleClass g)))) :=
  full g (towerD4 h) t data

open Forms.Quarter

/-- The concrete difference in Example 8.5 is transcendental over D4
under the finite presentations and the common logarithmic comparison. -/
theorem quinticD4 (h : Presentations) (tst : Comparison) {a : ℝ}
    (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    Transcendental D4
      ((d (1/3)*Forms.P (1/3) (1/(2*a)) (t (1/3)) -
        (1+d (1/3))/2 * Forms.F (1/3) (1/(2*a)) : ℝ) : ℂ) :=
  quintic_difference_transcendental (towerD4 h) tst ha hp

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
