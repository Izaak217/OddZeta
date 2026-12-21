module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdRelative

/-! # The ordinary-field formula and the optional descent · v3.0.7

Proposition 8.6 uses two distinct comparisons. Only the first one
requires the third-kind triangle. Descent of the logarithmic degree
requires ordinary independence over the field of residuals alone.
The initial field is not required to sit in the old period tower.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)]
variable {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {U : Type} [Fintype U] {E : IntermediateField ℚ ℂ}

/-- Formula (8.12), in the actual field after ordinary adjunction.
This uses no independence of the ordinary readings over the initial field. -/
theorem Differential.ordinary_formula (g : Differential s) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    (hi : AlgebraicIndependent (generated (ordinaryBase E D) g.L) (triangle s))
    (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D)
        (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) :=
  g.kernel_degree (ground D hE hT) hi b

/-- Formula (8.13). The only independence test needed for exchanging
fields concerns ordinary readings on the chosen point basis, over the
logarithmic kernel of the selected rows. -/
theorem Differential.residual_exchange (g : Differential s)
    (hE : algebraicClosure ℚ ℂ ≤ E) (b : U → Square J)
    (h : AlgebraicIndependent
      (generated E (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b)))
      (D.restrict s.S).ordinary) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D)
        (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) =
      Algebra.trdeg E (generated E (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) := by
  rw [base_eq s hE]
  exact Kernel.exchange (E := E)
    (z := Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b)) h

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
