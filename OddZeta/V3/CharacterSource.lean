module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterGeometry
public import OddZeta.V3.CharacterPaths
public import OddZeta.V3.CharacterBaer
import Mathlib.Tactic.NormNum

/-! # The inputs on the marked systems before normalization · v3.0.0

The geometric rules below are uniform under changes of bases. The
relative multiplicative group carries its actual analytic path and
power covers. The only higher operations are the canonical common
quotient pullback and pushout of unit lines.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

variable {H : Subgroup Gamma}

/-- Admissibility is unchanged when the two columns of a marked pair
are rescaled by arbitrary nonzero rational factors. -/
def RationalFrames (R : RowTheory H ℚ_[2]) : Prop :=
  ∀ (u : H → Bool → ℚ_[2]) (v : Bool → ℂ), R.presented Bool u v →
    ∀ (a : Bool → ℚ), (∀ i, a i ≠ 0) → R.presented Bool
      (fun g i => (a i : ℚ_[2]) * u g i) (fun i => (a i : ℂ) * v i)

/-- The particular change of basis used in the two marked coordinates. -/
theorem RationalFrames.scale {R : RowTheory H ℚ_[2]} (D : RationalFrames R) :
    Kummer.ScaleRule R := by
  intro b v h q hq
  let a : Bool → ℚ := fun i => if i then q else 1
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    cases i <;> simp [a, hq]
  convert D _ _ h a ha using 1
  · funext g i
    cases i <;> simp [pairRow, a]
  · funext i
    cases i <;> simp [pairRow, a]

/-- Elementary presentations over one common cyclotomic field. -/
structure BaseInput (s : Finset Index) where
  /-- Geometric rows and their symmetric and tensor operations. -/
  rows : RowTheory (group s) ℚ_[2]
  /-- The marked sum of the trivial and Tate lines. -/
  tate : rows.presented Bool (fun g => pairRow (OddZeta.tate g.val))
    (pairRow (Kummer.pathIntegral (Kummer.ray tau)))
  /-- The unit path, the loop and power-cover comparison on the
  relative multiplicative group. -/
  paths : Kummer.PathComparison rows
  /-- Rational frames in both realizations. -/
  frames : RationalFrames rows

/-- Construct the original logarithmic geometric interface over the
actual common field of each test. -/
def baseGeometry (D : ∀ s, BaseInput s) : BasicGeometry where
  rows s := (D s).rows
  tateRow s := by
    have h := (D s).tate
    rwa [Kummer.ray_integral] at h
  paths s := (D s).paths.rule
  scale s := (D s).frames.scale

/-- The first-degree theorem from the unnormalized geometric comparison
on the multiplicative group. -/
theorem first_from_paths (D : ∀ s, BaseInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers (values ∘ includeFirst) :=
  joint_first (baseGeometry D) test

/-- The entire proof input over the given common field, with the
higher comparison restricted only by the weight and nonsingularity. -/
structure FieldInput (s : Finset Index) extends BaseInput s where
  /-- Admissible marked pullbacks and pushouts. -/
  operations : Baer.Operations (group s) rows
  /-- Simultaneous realizations of nonsingular localized pairs. -/
  comparison : ∀ w, 1 < w → RealizedDegree s w rows operations.extensions

/-- Assemble the uniform geometric data without assuming the entry
formula for a Baer sum or the period of a path. -/
def common (D : ∀ s, FieldInput s) : CommonGeometry where
  toBasicGeometry := baseGeometry fun s => (D s).toBaseInput
  extensions s := (D s).operations.extensions
  upper s := (D s).comparison

/-- The joint result supplied by these external geometric inputs and
the fixed-line test. This statement has the full primitive numerical
family and no independent rank or nonsplitting assumption. -/
theorem joint_from_pairs (D : ∀ s, FieldInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_common (common D) test

end OddZeta.V3.Character

#lint+ docBlameThm
