module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSource
public import OddZeta.V3.CharacterAbsolute
public import OddZeta.V3.CharacterCommonKernel

/-! # Primitive values from smooth absolute systems · v3.0.0

This entry point requires admissibility of the original smooth
suspensions, their standard comparisons and the closure rule for
saturated subobjects. It no longer takes admissibility of a selected
relative extension as an input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Cube

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}
  {N w : ℕ} {u : Point N} {O : Baer.Operations H R}

/-- A motivic top pullback and its ordinary comparisons. The arithmetic
and Hodge formulas allow arbitrary splittings of the marked quotient. -/
structure RealizedClass (M : Motivic.Realization H w (ZMod N)ˣ) (D : Diagram H w u) where
  /-- The class of the extension after twisting. -/
  motive : M.motivic
  /-- Étale realization in any marked splitting. -/
  etale : ∃ x : D.arithmetic.E, D.arithmetic.D.res x = D.arithmetic.D.A.generator ∧
    M.etale motive = Motivic.twisted w (D.action.atLift x)
  /-- The real Hodge realization at every embedding in rational splittings. -/
  hodge : ∀ t, ∃ (x : (D.arch t).E) (q : ℚ),
    (D.arch t).D.res x = (D.arch t).D.A.generator ∧ (D.arch t).D.row x = q ∧
    M.hodge motive t = ((D.arch t).D.row ((D.form t).omega - tau ^ w • x) / tau ^ w).im

/-- Geometry from the two ordinary arrows of the suspension and the
marked common subobject, combined with the motivic comparison. -/
def RealizedClass.compatible {M : Motivic.Realization H w (ZMod N)ˣ} {D : Diagram H w u}
    (C : RealizedClass M D) {G : Smooth.Admission O} (S : Absolute G D) (hw : 1 < w) :
    Diagram.Compatible O.extensions M D where
  motive := C.motive
  etale := C.etale
  hodge := C.hodge
  geometric := S.geometric hw

variable {s : Finset Index}

/-- Geometric comparisons at the original pairs, with smooth absolute
admissibility and a common motivic realization in this degree. -/
structure AbsoluteDegree (s : Finset Index) (w : ℕ) {R : RowTheory (group s) ℚ_[2]}
    {O : Baer.Operations (group s) R} (G : Smooth.Admission O) where
  /-- Common realization on the cyclotomic field. -/
  realization : Motivic.Realization (group s) w (ZMod (level s))ˣ
  /-- The ordinary marked relative pairs. -/
  pair : ∀ u : Point (level s), Marked (group s) (level_pos s) w u
  /-- The common motivic classes identified by localization. -/
  classes : ∀ u, RealizedClass realization (pair u).diagram
  /-- Smooth cohomological presentations before selecting the top residue. -/
  absolute : ∀ u, Absolute G (pair u).diagram

/-- Recover all the marked comparisons from these absolute systems. -/
def AbsoluteDegree.degree {R : RowTheory (group s) ℚ_[2]} {O : Baer.Operations (group s) R}
    {G : Smooth.Admission O} (S : AbsoluteDegree s w G) (hw : 1 < w) :
    RealizedDegree s w R O.extensions where
  realization := S.realization
  pair := S.pair
  compatible u := (S.classes u).compatible (S.absolute u) hw

/-- The external geometric data over a given cyclotomic field. -/
structure AbsoluteInput (s : Finset Index) extends BaseInput s where
  /-- Admissible geometric operations on the marked systems. -/
  operations : Baer.Operations (group s) rows
  /-- Closure under common saturated subobjects. -/
  admission : Smooth.Admission operations
  /-- Uniform comparison in each higher degree. -/
  comparison : ∀ w, 1 < w → AbsoluteDegree s w admission

/-- Assemble the geometric hypothesis of the primitive theorem. -/
def AbsoluteInput.input (D : AbsoluteInput s) : FieldInput s where
  toBaseInput := D.toBaseInput
  operations := D.operations
  comparison w hw := (D.comparison w hw).degree hw

/-- The actual simultaneous primitive family from absolute smooth
presentations, motivic realization and the fixed-line theorem. -/
theorem joint_absolute (D : ∀ s, AbsoluteInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_from_pairs (fun s => (D s).input) test


end OddZeta.V3.Character

#lint+ docBlameThm

