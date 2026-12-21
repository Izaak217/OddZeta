module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianActual
public import OddZeta.V3.LerchExteriorCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Canonical matrices for the joint primitive Lerch theorem · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


/-- The normalized differences of all actual finite valuations. -/
def first (J : Finset Index) : lowPart J 1 → Place → ℂ :=
  matrixOne J (canonical.diff ∘ bracketTensor)

/-- The full alternating tensor at weight two with rational bracket coordinates. -/
def second (J : Finset Index) : lowPart J 2 → Square Brackets :=
  matrixTwo J bracketTensor (pair (D := canonical) bracketTensor_universal)

/-- The remaining marked comparison at weight two. -/
abbrev Geometry : Prop := Presentations canonical

/-- Rows and ranks for any two selections of maximal sets of columns. -/
def classes {J : Finset Index} (G : Geometry) (A : Selection (first J)) (B : Selection (second J)) :=
  actualClasses (D := canonical) (J := J) bracketTensor_universal
    (exteriorCoordinates bracketTensor_universal G) A B

/-- Both finite kernel inclusions, including the rational branch terms. -/
theorem kernels (G : Geometry) (J : Finset Index) :
    KernelLands (first J) (entries (lowPart J 1)) ∧
      KernelLands (second J) (entries (lowPart J 2)) :=
  ⟨kernel_one J, Alternating.kernel_two bracketTensor_universal G J⟩

variable {J : Finset Index} {A : Selection (first J)} {B : Selection (second J)}

/-- The obstruction part requires only the upper-bound comparison of marked
extensions. All finite-place and rank data are constructed. -/
theorem necessary (G : Geometry)
    (h : AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values)) :
    (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) ∧
      LinearIndependent AlgNumbers (second J) :=
  Alternating.necessary bracketTensor_universal G h

/-- Joint independence of the chosen family, relative transcendence degree
and all algebraic relations over the benchmark. -/
theorem conclusion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Geometry) (rows : Products.Stages (classes G A B)) :
    Conclusion J canonical (exterior bracketTensor_universal G) A B :=
  Alternating.conclusion C tc bracketTensor_universal G rows

/-- The full primitive Lerch criterion. The remaining inputs concern only
geometric realizations, marked comparisons and fixed lines. -/
theorem criterion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Geometry) (rows : Products.Stages (classes G A B)) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) ∧
        LinearIndependent AlgNumbers (second J) :=
  (conclusion C tc G rows).joint_criterion

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
