module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterConstants
public import OddZeta.V3.CharacterFrequency
public import OddZeta.V3.CharacterTateArithmetic
public import OddZeta.V3.CharacterTateHodge

/-! # The conductor theorem from comparison into the original pairs · v3.0.0

The external maps are the realization of the morphism from a motivic
Tate extension into the twisted relative system. They compare the unit,
the final ordered quotient and the actions or filtrations. None of the
maps needs to identify a projected generator or a period matrix.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Cube

variable {H : Subgroup Gamma} {N w : ℕ} {hN : 0 < N} {u : Point N}

/-- A motivic extension mapped to the original relative cohomology,
with the usual interpretation of the two realization functors. -/
structure ClassMaps (M : Motivic.Origin H w (ZMod N)ˣ) (U : Marked H hN w u) where
  /-- The extension in the motivic category. -/
  motive : M.motivic
  /-- Comparison with the ordinary Galois action on the original pair. -/
  arithmetic : ArithmeticMap U
  /-- The arithmetic class is the class of this extension. -/
  etale : ∃ x : arithmetic.ext.Lift, M.etale motive =
    (Motivic.coboundary H w).range.mkQ (arithmetic.ext.entry x)
  /-- Comparison with ordinary filtered cohomology at every embedding. -/
  arch : ∀ t, HodgeMap U t
  /-- The Hodge class is given by the imaginary part in the Tate frame. -/
  hodge : ∀ t, M.hodge motive t = (arch t).ext.coefficient.im

/-- The calculated comparisons in the top pullback agree with the
classes of the original motivic extension. -/
def ClassMaps.realized {M : Motivic.Origin H w (ZMod N)ˣ} {U : Marked H hN w u}
    (D : ClassMaps M U) (hw : 1 < w) (hf : H.index ≠ 0) :
    RealizedClass M.realization U.diagram where
  motive := D.motive
  etale := by
    obtain ⟨x,hx⟩ := D.etale
    exact ⟨D.arithmetic.send x.val, D.arithmetic.generator hw hf x,
      hx.trans (D.arithmetic.class_eq x)⟩
  hodge t := by
    obtain ⟨q,hq⟩ := (D.arch t).rational
    exact ⟨(D.arch t).send (D.arch t).ext.betti, q, (D.arch t).generator, hq,
      (D.hodge t).trans ((D.arch t).reading hw)⟩

variable {s : Finset Index}

/-- Unselected comparison and smooth presentations in a single degree. -/
structure PairDegree (s : Finset Index) (w : ℕ) {R : RowTheory (group s) ℚ_[2]}
    {O : Baer.Operations (group s) R} (G : Smooth.Admission O) where
  /-- Ordinary arithmetic and Hodge realizations over the common field. -/
  origin : Motivic.Origin (group s) w (ZMod (level s))ˣ
  /-- Unprojected localization sequences. -/
  pair : ∀ u : Point (level s), Marked (group s) (level_pos s) w u
  /-- Morphisms from extensions, in the two realizations. -/
  classes : ∀ u, ClassMaps origin (pair u)
  /-- Absolute smooth presentations, also before applying the power projector. -/
  absolute : ∀ u, Absolute G (pair u).diagram

/-- Tate uniqueness identifies the projected arithmetic and Hodge readings. -/
def PairDegree.degree {R : RowTheory (group s) ℚ_[2]} {O : Baer.Operations (group s) R}
    {G : Smooth.Admission O} (D : PairDegree s w G) (hw : 1 < w) :
    ConductorDegree s w G where
  origin := D.origin
  pair := D.pair
  classes u := (D.classes u).realized hw (group_finite s)
  absolute := D.absolute

/-- All external data at one common level with comparison on ordinary pairs. -/
structure PairInput (s : Finset Index) extends BaseInput s where
  /-- Pullbacks, pushouts and the order-one admissibility rule. -/
  operations : Baer.Operations (group s) rows
  /-- Admissibility for smooth systems and their common saturated subobjects. -/
  admission : Smooth.Admission operations
  /-- Higher comparisons without conditions on selected classes. -/
  higher : ∀ w, 1 < w → PairDegree s w admission

/-- Pass from maps of realized extensions to the conductor hypotheses. -/
def PairInput.conductor (D : PairInput s) : ConductorInput s where
  toBaseInput := D.toBaseInput
  operations := D.operations
  admission := D.admission
  higher w hw := (D.higher w hw).degree hw

/-- The full primitive family under comparison on the original pairs. -/
theorem joint_realized (D : ∀ s, PairInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_conductor (fun s => (D s).conductor) test

/-- Both constants remain independent over all the order-one data. -/
theorem zetaSeven_catalan_realized (D : ∀ s, PairInput s)
    (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent Distribution.lowField
      (fun b : Bool => if b then riemannZeta 7 else (catalan : ℂ)) :=
  zetaSeven_catalan (fun s => (D s).conductor) test

end OddZeta.V3.Character

#lint+ docBlameThm

