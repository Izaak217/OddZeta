module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdBase
public import OddZeta.V3.LegendreDependentThirdDecomposition
public import OddZeta.V3.LegendreOrdinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The coefficient field can be enlarged by any finite or infinite family
before applying the elliptic comparison on the selected basis points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {E : IntermediateField ℚ ℂ} {W : Type} {w : W → ℂ}

open Period Elliptic

/-- Independent-point geometric tests with ordinary coefficients not yet
adjoined. The independence premise is discharged by the point selection. -/
def Tests (s : D.Selection) (E : IntermediateField ℚ ℂ) (w : W → ℂ) : Prop :=
  (∀ i, IndependentModTorsion (fun j : s.S i => Forms.Abel.marked (D.hm i) (D.t i j))) →
    ∀ N (d : Slice I (Period.Affine (fun i => s.S i)) N →
      (generated E w).restrictScalars ℚ),
        Nonempty (GeometricTest (D.restrict s.S).M (pathValues (D.restrict s.S)) N d)

/-- Joint geometric comparison on the basis, with the extra constants
adjoined in advance. -/
theorem Tests.compare (t : Tests s E w) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) :
    AlgebraicIndependent (generated E w) (D.restrict s.S).numbers := by
  let L := generated E w
  have hL : algebraicClosure ℚ ℂ ≤ L.restrictScalars ℚ :=
    fun _ hx => L.algebraMap_mem (⟨_,hE hx⟩ : E)
  have ht : 2*(Real.pi:ℂ)*Complex.I ∈ L.restrictScalars ℚ :=
    L.algebraMap_mem (⟨_,hT⟩ : E)
  exact joint_legendre (D.restrict s.S) hL ht (t s.points)

omit [Fintype I] [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] in
/-- Adjoining extra constants after the ordinary paths gives a subfield
of the field formed in the opposite order. -/
theorem joint_le (D : Samples J) (E : IntermediateField ℚ ℂ) (w : W → ℂ) :
    (generated (ordinaryBase E D) w).restrictScalars ℚ ≤
      ordinaryBase ((generated E w).restrictScalars ℚ) D := by
  let L := (generated E w).restrictScalars ℚ
  let F := ordinaryBase L D
  have he : E ≤ F := fun _ hx =>
    early_le L D ((generated E w).algebraMap_mem (⟨_,hx⟩ : E))
  have hb : ordinaryBase E D ≤ F := by
    change generated E D.ordinary ≤ IntermediateField.extendScalars he
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact IntermediateField.subset_adjoin L (Set.range D.ordinary) ⟨a,rfl⟩
  change generated (ordinaryBase E D) w ≤ IntermediateField.extendScalars hb
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a,rfl⟩
  exact early_le L D (IntermediateField.subset_adjoin E (Set.range w) ⟨a,rfl⟩)

/-- The normalized triangle is independent over the ordinary field
enlarged by all additional constants, regardless of dependencies in them. -/
theorem Tests.triangle (t : Tests s E w) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) :
    AlgebraicIndependent (generated (ordinaryBase E D) w) (triangle s) := by
  let L := (generated E w).restrictScalars ℚ
  let F := ordinaryBase L D
  let K := (generated (ordinaryBase E D) w).restrictScalars ℚ
  have he : E ≤ L := fun _ hx => (generated E w).algebraMap_mem (⟨_,hx⟩ : E)
  have hi : AlgebraicIndependent F (Dependent.triangle s) :=
    triangle_independent (s := s) (hE.trans he) (he hT) (t.compare hE hT)
  let : Algebra K F := (IntermediateField.inclusion (joint_le D E w)).toRingHom.toAlgebra
  have : IsScalarTower K F ℂ := .of_algebraMap_eq fun _ => rfl
  change AlgebraicIndependent K (Dependent.triangle s)
  exact hi.restrictScalars (algebraMap K F).injective

/-- Geometric kernel formula. There is no hypothesis about separation
of old logarithms, nor any comparison at dependent points. -/
theorem Differential.geometric_kernel (g : Differential s) (t : Tests s E g.L)
    (hE : algebraicClosure ℚ ℂ ≤ E) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    {U : Type} [Fintype U] (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg (ordinaryBase E D)
        (generated (ordinaryBase E D) (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) :=
  g.kernel_degree (ground D hE hT) (t.triangle hE hT) b

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
