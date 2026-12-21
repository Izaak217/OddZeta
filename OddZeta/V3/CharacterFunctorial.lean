module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterOrdinary
public import OddZeta.V3.CharacterRealizedConductor
public import OddZeta.V3.CharacterArithmeticFunctor
public import OddZeta.V3.CharacterHodgeFunctor

/-! # Primitive conductor values from the ordinary geometric functors · v3.0.0

The unselected relative and smooth data, the exact functors, the
ordinary Yoneda interpretation, and the fixed-line test are external.
The extension is constructed in the faithful Betti fiber. Its geometric
admissibility comes from ordinary smooth systems, using direct images on
open neighborhoods. The two realized comparisons are calculated from
naturality on the original pairs and uniqueness of the top Tate line.
The finite coefficient argument is only for individual extensions.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Cube

variable {H : Subgroup Gamma} {N w : ℕ} {hN : 0 < N} {u : Point N}

/-- Ordinary realization functors and the Yoneda class of each Tate
extension with a map into the original pair. Neither the existence of
such an extension nor the entries of a selected comparison are assumed. -/
structure Functors (O : Motivic.Origin H w (ZMod N)ˣ) (B : Localization ℚ N (w-1))
    (M : Marked H hN w u) where
  /-- The original localization morphisms in a faithful exact fiber. -/
  marking : Betti.Marking B
  /-- Ordinary arithmetic realization. -/
  arithmetic : Betti.Arithmetic marking M
  /-- Ordinary filtered realizations over the conjugate embeddings. -/
  arch : ∀ t, Betti.Archimedean marking M t
  /-- Yoneda interpretation after twisting the short exact sequence. -/
  yoneda : Betti.Sequence marking → O.motivic
  /-- Arithmetic realization of the Yoneda class in any splitting. -/
  etale : ∀ S, ∃ x : (arithmetic.extension S).Lift,
    O.etale (yoneda S) =
      (Motivic.coboundary H w).range.mkQ ((arithmetic.extension S).entry x)
  /-- Real Hodge realization of the same class in rational and filtered splittings. -/
  hodge : ∀ S t, O.hodge (yoneda S) t = ((arch t).extension S).coefficient.im

/-- Construct the class by a kernel in the faithful fiber and realize the
two marked arrows by the ordinary exact functors. -/
def Functors.classes {O : Motivic.Origin H w (ZMod N)ˣ} {B : Localization ℚ N (w-1)}
    {M : Marked H hN w u} (U : Functors O B M) (hB : B.row B.unit = 1) :
    ClassMaps O M :=
  let S := Classical.choice (U.marking.sequence hN hB)
  { motive := U.yoneda S
    arithmetic := U.arithmetic.arithmeticMap S
    etale := U.etale S
    arch := fun t => (U.arch t).hodgeMap S hB
    hodge := U.hodge S }

variable {s : Finset Index}

/-- Cohomology and comparison data in a single degree at the common
cyclotomic field. -/
structure OrdinaryDegree (s : Finset Index) (w : ℕ) {R : RowTheory (group s) ℚ_[2]}
    {O : Baer.Operations (group s) R} (G : Smooth.Admission O) where
  /-- Integral and rational arithmetic comparison on individual extensions. -/
  origin : Motivic.Origin (group s) w (ZMod (level s))ˣ
  /-- Original localization, geometric power maps and analytic comparison. -/
  pair : ∀ u : Point (level s), Marked (group s) (level_pos s) w u
  /-- Smooth absolute presentations and ordinary cohomological comparisons. -/
  smooth : ∀ u, OrdinaryData G (pair u)
  /-- The two ordinary realization functors on the motivic objects. -/
  functors : ∀ u, Functors origin (smooth u).rational (pair u)

/-- Build the required comparison maps by realizing the short exact
sequence, and assemble the smooth presentations by open descent. -/
def OrdinaryDegree.degree {R : RowTheory (group s) ℚ_[2]} {O : Baer.Operations (group s) R}
    {G : Smooth.Admission O} (D : OrdinaryDegree s w G) : PairDegree s w G where
  origin := D.origin
  pair := D.pair
  classes u := (D.functors u).classes (D.smooth u).one
  absolute u := (D.smooth u).absolute

/-- All fieldwise data before any extension or projector is selected. -/
structure OrdinaryInput (s : Finset Index) extends BaseInput s where
  /-- Allowed operations on the geometric rows. -/
  operations : Baer.Operations (group s) rows
  /-- Admissibility for the original smooth objects and closure under
  saturated common subobjects. -/
  admission : Smooth.Admission operations
  /-- Unselected data at every higher weight. -/
  higher : ∀ w, 1 < w → OrdinaryDegree s w admission

/-- Ordinary data give the comparison on original relative pairs. -/
def OrdinaryInput.pairs (D : OrdinaryInput s) : PairInput s where
  toBaseInput := D.toBaseInput
  operations := D.operations
  admission := D.admission
  higher w hw := (D.higher w hw).degree

/-- All noncritical primitive Dirichlet values, prime logarithms and π
under the ordinary functorial comparisons and the fixed-line test. -/
theorem joint_functorial (D : ∀ s, OrdinaryInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_realized (fun s => (D s).pairs) test

/-- In particular the actual zeta and Catalan coordinates over the field
generated by all first-degree entries. -/
theorem zetaSeven_catalan_functorial (D : ∀ s, OrdinaryInput s)
    (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent Distribution.lowField
      (fun b : Bool => if b then riemannZeta 7 else (catalan : ℂ)) :=
  zetaSeven_catalan_realized (fun s => (D s).pairs) test

end OddZeta.V3.Character

#lint+ docBlameThm

