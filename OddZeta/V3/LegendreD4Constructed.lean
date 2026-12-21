module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreD4Bridges
public import OddZeta.V3.LegendreDependentThirdConstructed
public import OddZeta.V3.LegendreD4Rank

/-! # Constructed D4 third-kind rank formulas and quintic transcendence · v3.0.8

Combines:
1. The Section 8.6 principal-divisor construction `canonicalDifferential s`
   (`OddZeta.V3.LegendreDependentThirdConstructed`, eliminating the external
   `g : Differential s` parameter), and
2. The Section 4–7 branch-theorem tower `towerD4_from_sections`
   (`OddZeta.V3.LegendreD4Bridges`, replacing opaque `Presentations` / `Checks`
   with actual branch-theorem calls),

to establish formulas (8.9), (8.10), and Example 8.5 over the numerical
coefficient field `D_4`. Named `LegendreD4Constructed` to accurately reflect
that all internal constructions are supplied while cited external geometric
theorems remain explicit parameters.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Beta Third Third.Dependent Forms.Abel
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable [Fintype I] [∀ i, LinearOrder (J i)]

/-- **Formula (8.9) over `D_4` (constructed)**:
For any finite selection `b : U → Square J` of actual third-kind elliptic
integrals on pairwise nonisogenous non-CM Legendre curves with arbitrary
(possibly dependent or torsion) algebraic interior endpoints, the relative
transcendence degree over `ordinaryBase D4 D` equals the `AlgNumbers`-rank
of `formalRow (canonicalDifferential s) ∘ b`.
Both the Section 8.6 principal-divisor differential and the `D_4` logarithmic
tower are constructed internally from Sections 4–8. -/
theorem selectedD4_constructed (h : SectionInputs) (t : Comparison)
    (data : Tests s D4 (chosen (canonicalDifferential s)).w)
    {U : Type} [Fintype U] (b : U → Square J) :
    Algebra.trdeg (ordinaryBase D4 D) (generated (ordinaryBase D4 D) (value D ∘ b)) =
      ↑(Module.finrank AlgNumbers
        (Submodule.span AlgNumbers (Set.range (formalRow (canonicalDifferential s) ∘ b)))) :=
  selected (canonicalDifferential s) (towerD4_from_sections h) t data b

/-- **Formula (8.10) over `D_4` (constructed)**:
For the full square of third-kind integrals on all curves simultaneously,
the relative transcendence degree over `ordinaryBase D4 D` equals
`∑ i, C(pointRank_i + 1, 2) + dim_{AlgNumbers} ⟨poleClass (canonicalDifferential s) mod Λ⟩`. -/
theorem fullD4_constructed (h : SectionInputs) (t : Comparison)
    (data : Tests s D4 (chosen (canonicalDifferential s)).w) :
    Algebra.trdeg (ordinaryBase D4 D) (generated (ordinaryBase D4 D) (value D)) =
      ↑((∑ i, Nat.choose (pointRank (D.hm i) (D.t i) + 1) 2) +
        Module.finrank AlgNumbers (Submodule.span AlgNumbers
          (Set.range (prior.mkQ ∘ poleClass (canonicalDifferential s))))) :=
  full (canonicalDifferential s) (towerD4_from_sections h) t data

open Forms.Quarter

/-- **Example 8.5 over `D_4` (constructed)**:
The concrete quintic-endpoint third-kind elliptic integral difference is
transcendental over `D_4`, using `towerD4_from_sections` and the common
logarithmic comparison `Comparison`. -/
theorem quinticD4_constructed (h : SectionInputs) (tst : Comparison) {a : ℝ}
    (ha : 1 < a) (hp : a ^ 5 - a - 1 = 0) :
    Transcendental D4
      ((d (1 / 3) * Forms.P (1 / 3) (1 / (2 * a)) (t (1 / 3)) -
        (1 + d (1 / 3)) / 2 * Forms.F (1 / 3) (1 / (2 * a)) : ℝ) : ℂ) :=
  quintic_difference_transcendental (towerD4_from_sections h) tst ha hp

end OddZeta.V3.Legendre.LogBridge

end

#lint+ docBlameThm
