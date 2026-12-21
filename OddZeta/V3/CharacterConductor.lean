module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterAbsoluteSource
public import OddZeta.V3.CharacterOrigin
public import OddZeta.V3.CharacterRepresentative
public import OddZeta.V3.CharacterCancellation

/-! # Conductor periods, the full primitive list · v3.0.0

The joint assertion concerns actual numerical values. It uses smooth
absolute presentations through the face suspension, motivic and
geometric comparisons, and the fixed-line test. The finite extension
systems precede the choice of integral representatives. In particular
none of the data assumes kernel rank, a nonsplitting result, or a
numerical independence statement.

The source list for the external functorial comparisons is recorded
in `CharacterGeometry`. The finite coefficient interface only requires
the compatibility for an individual twisted extension at a time.
The local and global cohomology rules of `CharacterSuspension` and
the admissibility rules for original smooth systems in
`CharacterSmooth` remain geometric inputs. The statements here do not
claim that those comparison or fixed-line theorems have been proved in
the Lean library.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Cube

variable {s : Finset Index} {w : ℕ}

/-- One weight of the primitive calculation, prior to the construction
of the arithmetic cocycle or a selected extension. -/
structure ConductorDegree (s : Finset Index) (w : ℕ) {R : RowTheory (group s) ℚ_[2]}
    {O : Baer.Operations (group s) R} (G : Smooth.Admission O) where
  /-- Comparison systems on the actual common field, with finite extensions. -/
  origin : Motivic.Origin (group s) w (ZMod (level s))ˣ
  /-- The ordinary marked pairs at nonsingular arguments. -/
  pair : ∀ u : Point (level s), Marked (group s) (level_pos s) w u
  /-- Realization of the motivic top pullback with its prescribed markings. -/
  classes : ∀ u, RealizedClass origin.realization (pair u).diagram
  /-- Ordinary smooth presentations at the same arguments. -/
  absolute : ∀ u, Absolute G (pair u).diagram

/-- The finite systems supply the complete arithmetic realization used in
the smooth comparison. -/
def ConductorDegree.degree {R : RowTheory (group s) ℚ_[2]} {O : Baer.Operations (group s) R}
    {G : Smooth.Admission O} (U : ConductorDegree s w G) : AbsoluteDegree s w G where
  realization := U.origin.realization
  pair := U.pair
  classes := U.classes
  absolute := U.absolute

/-- The fieldwise input at all conductors, with the order-one path input
kept separate from the higher extensions. -/
structure ConductorInput (s : Finset Index) extends BaseInput s where
  /-- Geometric pullbacks and pushouts of marked units. -/
  operations : Baer.Operations (group s) rows
  /-- Admissibility for smooth systems and their saturated common subobjects. -/
  admission : Smooth.Admission operations
  /-- Comparison at all higher weights. -/
  higher : ∀ w, 1 < w → ConductorDegree s w admission

/-- Realize the unprojected common field data and the marked relative comparisons. -/
def ConductorInput.absolute (D : ConductorInput s) : AbsoluteInput s where
  toBaseInput := D.toBaseInput
  operations := D.operations
  admission := D.admission
  comparison w hw := (D.higher w hw).degree

/-- The common geometric system, including the positive logarithmic paths. -/
def conductorGeometry (D : ∀ s, ConductorInput s) : Geometry :=
  (common fun s => (D s).absolute.input).geometry

/-- The full simultaneous family of π, all prime logarithms and all
noncritical primitive Dirichlet values, over the algebraic numbers. -/
theorem joint_conductor (D : ∀ s, ConductorInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_absolute (fun s => (D s).absolute) test

/-- A nonreal primitive character and its conjugate give two independent
actual complex coordinates under the same geometric hypotheses. -/
theorem conjugates_conductor (D : ∀ s, ConductorInput s) (test : ∀ s, (D s).rows.FixedLine)
    (i : Index) (hi : i.χ ≠ i.χ⁻¹) :
    AlgebraicIndependent AlgNumbers (fun b : Bool =>
      if b then starRingEnd ℂ i.value else i.value) :=
  conjugates_geometric (conductorGeometry D) test i hi

/-- For a fixed common level the unprojected circular representatives
may be taken jointly with the whole logarithmic part. -/
theorem representatives_conductor (D : ∀ s, ConductorInput s) (test : ∀ s, (D s).rows.FixedLine)
    {I : Type} [Fintype I] {m : ℕ} [NeZero m] (a : I → (ZMod m)ˣ)
    (hi : Function.Injective a) (ha : ∀ i j, a i ≠ -a j) :
    AlgebraicIndependent AlgNumbers (Sum.elim (Distribution.circular a) Distribution.lowValues) :=
  Distribution.joint_circular a hi ha (conductorGeometry D) test


end OddZeta.V3.Character

#lint+ docBlameThm

