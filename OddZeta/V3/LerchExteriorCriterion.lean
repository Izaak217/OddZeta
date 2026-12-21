module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorActual
public import OddZeta.V3.LerchPrimitiveActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive Lerch criterion over the actual alternating square · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


variable {V P : Type} [AddCommGroup V] [Module ℂ V]
    {D : Places V P} {J : Finset Index}

/-- The upper bound of weight two on the full endpoint matrix, using the
geometric exact sequence and no fixed-line implication. -/
theorem kernel_two (U : Universal D.v) (G : Presentations D) (J : Finset Index) :
    KernelLands (matrixTwo J D.v (pair U)) (entries (lowPart J 2)) :=
  (exterior U G).kernel J

/-- The necessary direction uses no period-conjecture input. -/
theorem necessary (U : Universal D.v) (G : Presentations D)
    (h : AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values)) :
    (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v (pair U)) := by
  obtain ⟨A⟩ := selection_exists (matrixOne J (D.diff ∘ D.v))
  obtain ⟨B⟩ := selection_exists (matrixTwo J D.v (pair U))
  exact joint_necessary A B (D.kernel J) (kernel_two U G J) h

/-- The selected list, the relative transcendence degree and all relations
for a finite family of primitive twists and the complete benchmark. -/
theorem conclusion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (U : Universal D.v) (G : Presentations D)
    {A : Selection (matrixOne J (D.diff ∘ D.v))}
    {B : Selection (matrixTwo J D.v (pair U))}
    (rows : Products.Stages (actualClasses U (exteriorCoordinates U G) A B)) :
    Conclusion J D (exterior U G) A B :=
  actual_conclusion C tc U (exteriorCoordinates U G) rows

/-- All ranks in the joint criterion are computed on the original logarithmic
classes and the actual alternating square of their rational span. -/
theorem criterion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (U : Universal D.v) (G : Presentations D)
    {A : Selection (matrixOne J (D.diff ∘ D.v))}
    {B : Selection (matrixTwo J D.v (pair U))}
    (rows : Products.Stages (actualClasses U (exteriorCoordinates U G) A B)) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v (pair U)) :=
  (conclusion C tc U G rows).joint_criterion

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
