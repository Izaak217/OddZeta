module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdRelative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Geometric comparison over one enlarged field controls all intermediate
initial fields, including fields with nonlinear relations among logarithms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {B : IntermediateField ℚ ℂ} {U : Type} [Fintype U]
variable {E H : IntermediateField ℚ ℂ}

open Period Elliptic

/-- The symmetric rank and the logarithmic kernel over the original
coefficient field, for every intermediate early field. Only geometric
tests on a basis of the points over the enlarged field are used here. -/
theorem Differential.arbitrary (g : Differential s) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) (h : E ≤ H) (hL : ∀ p, g.L p ∈ H)
    (data : (∀ i, IndependentModTorsion
      (fun j : s.S i => Forms.Abel.marked (D.hm i) (D.t i j))) →
      ∀ N (d : Slice I (Period.Affine (fun i => s.S i)) N → H),
        Nonempty (GeometricTest (D.restrict s.S).M (pathValues (D.restrict s.S)) N d))
    (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg E (generated E (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) :=
  g.relative_kernel hE hT h hL
    (joint_legendre (D.restrict s.S) (hE.trans h) (h hT) (data s.points)) b

/-- It suffices to enlarge the coefficient field by the finite list of
original logarithms. This version uses exactly the same geometric tests
as the selected ordinary-field formula. -/
theorem Differential.early_kernel (g : Differential s) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) (t : Tests s E g.L) (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg E (generated E (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) := by
  let L := generated E g.L
  have h : E ≤ L.restrictScalars ℚ := fun _ hx => L.algebraMap_mem (⟨_,hx⟩ : E)
  exact g.arbitrary hE hT h (fun p => IntermediateField.subset_adjoin E (Set.range g.L)
    ⟨p,rfl⟩) t b

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
