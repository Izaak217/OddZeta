module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdKernelDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The kernel formula specialized to the actual elliptic readings.
Only the normalized basis triangle needs a period comparison.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {B : IntermediateField ℚ ℂ} {U : Type} [Fintype U]

omit [Fintype U] in
/-- The observations at the dependent endpoints have a model with
logarithmic residual given by the two eliminations. -/
theorem Differential.model (g : Differential s) (h : Ground D B) (b : U → Square J) :
    Kernel.Model B (symmetricRow s ∘ b) (T D ∘ b) (g.total ∘ b) (triangle s) := by
  intro u
  simp only [Function.comp_apply,symmetric_eval]
  exact g.twice h _

omit [Fintype I] [∀ i, LinearOrder (J i)] in
/-- All residuals lie in the extension by the original logarithms. -/
theorem Differential.total_in (g : Differential s) {L : IntermediateField B ℂ}
    (hL : ∀ p, g.L p ∈ L) (p : Square J) : g.total p ∈ L :=
  L.add_mem (hL p) (L.sum_mem fun _ _ => L.mul_mem (SubfieldClass.ratCast_mem _ _) (hL _))

/-- Exact decomposition over an arbitrary ordinary field, assuming
independence only of the normalized triangle over an extension containing
the original logarithms. -/
theorem Differential.decomposition (g : Differential s) (h : Ground D B)
    {L : IntermediateField B ℂ} (hL : ∀ p, g.L p ∈ L)
    (hi : AlgebraicIndependent L (triangle s)) (b : U → Square J) :
    Algebra.trdeg B (generated B (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg B (generated B (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) := by
  rw [h.field b]
  exact (g.model h b).degree (fun u => g.total_in hL (b u)) hi

/-- No logarithmic separation hypothesis is used. Adjoining just the finite
list of original logarithms suffices for the independence test. -/
theorem Differential.kernel_degree (g : Differential s) (h : Ground D B)
    (hi : AlgebraicIndependent (generated B g.L) (triangle s)) (b : U → Square J) :
    Algebra.trdeg B (generated B (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg B (generated B (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) :=
  g.decomposition h (L := generated B g.L)
    (fun p => IntermediateField.subset_adjoin B (Set.range g.L) ⟨p,rfl⟩) hi b

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
