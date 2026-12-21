module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterMarked
public import OddZeta.V3.CharacterSystems

/-! # Common-field realization data and the character theorem · v3.0.0

The mathematical sources for the external interfaces are grouped here
to distinguish them from the deductions performed by the preceding files.

* The marked face sequences, Künneth and localization in
  `Cube.FaceTower` and `Cube.Localization` refer to Dupont–Fresán,
  Proposition 2.4, (3.2), and Propositions A.5, A.9, A.11 and A.18,
  over the common field. The coordinate morphisms and transversality
  are in `CharacterPair` and `CharacterPower`.
* The filtered realization, strictness, and comparison by integration in
  `Cube.Logarithmic` use the logarithmic Hodge complex (Deligne,
  Hodge II §3.2 and III §8.3, Dupont–Fresán Proposition 3.8).
  The determinant sign and the actual integrals are in `CharacterDlog`,
  `CharacterOrientation` and `CharacterCube`.
* `Motivic.Sequence` takes the page data and the cycle range from
  Weibel, K-book VI, Theorems 4.1, 4.2 and 9.5(a), together with
  rational even vanishing, the odd K-group finiteness theorem and
  finite-coefficient comparison over a totally imaginary number field.
  `CharacterSpectral` derives survival and integral finite generation.
* The rational extension interpretation in `Motivic.Realization` uses
  Deligne–Goncharov §§1.1 and 1.6. The compatible geometric and integral
  realizations use Odd, Lemma 3.1 and the coefficient argument at (4.2)
  as in v2. The finite diagram comparison, geometric admissibility of the
  marked subquotient, and the single compatible Hodge and arithmetic
  realization remain explicit inputs. The passage to actual cochains
  and removal of coboundaries are in `CharacterRealization` and
  `CharacterDiagram`.
* The fixed-line test is Mon, Corollary 7.2 with §§5.3 and 8.1, in the
  coordinate interface of `OddZeta.BettiRows`. It is separate from
  the generation and comparison data and is applied after the rank
  and polynomial span calculations.

These interface descriptions identify which statements are still
external. They do not assert that the referenced papers or their
geometric categories have been formalized here.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

variable {s : Finset Index} {w : ℕ}

/-- One higher degree over the specified cyclotomic field. The source
is defined on all nonsingular roots of unity at this level, independently
of a finite test, a basis, or a list of prime logarithms. -/
structure RealizedDegree (s : Finset Index) (w : ℕ) (R : RowTheory (group s) ℚ_[2])
    (A : Extensions (group s) R) where
  /-- The common integral and rational realization functors in this degree. -/
  realization : Motivic.Realization (group s) w (ZMod (level s))ˣ
  /-- Exact face sequences, localized pairs, and period comparison. -/
  pair : ∀ u : Cube.Point (level s), Cube.Marked (group s) (level_pos s) w u
  /-- Compatibility of each top pullback with this motivic realization
  and admissibility of the geometric subquotient. -/
  compatible : ∀ u, Cube.Diagram.Compatible A realization (pair u).diagram

/-- Restriction to the points used in the noncritical comparison.
The half-turn supplies the conductor-one term. -/
def RealizedDegree.weight {R : RowTheory (group s) ℚ_[2]} {A : Extensions (group s) R}
    (D : RealizedDegree s w R A) (p : Finset Nat.Primes) :
    Cube.Weight p s w (group s) R A where
  realization := D.realization
  diagram i := (D.pair (Cube.point i)).diagram
  compatible i := D.compatible (Cube.point i)

/-- A single choice of compatible realization data, with no dependence
on the linear independence of the selected numerical values. -/
structure CommonGeometry extends BasicGeometry where
  /-- Stable category of geometrically marked extensions in each field. -/
  extensions : ∀ s, Extensions (group s) (rows s)
  /-- The localized, marked realizations for nonsingular angles. -/
  upper : ∀ s w, 1 < w → RealizedDegree s w (rows s) (extensions s)

/-- The abstract diagram inputs to the character theorem are constructed
by restriction, successive localization and evaluation of the forms. -/
def CommonGeometry.geometry (D : CommonGeometry) : Geometry where
  toBasicGeometry := D.toBasicGeometry
  extensions := D.extensions
  cubes p s w hw _ := (D.upper s w hw).weight p

/-- Simultaneous primitive values with the geometric input taken on
the original pairs, before any numerical or spectral projection. -/
theorem joint_common (D : CommonGeometry) (test : ∀ s, (D.rows s).FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_geometric D.geometry test

end OddZeta.V3.Character

#lint+ docBlameThm
