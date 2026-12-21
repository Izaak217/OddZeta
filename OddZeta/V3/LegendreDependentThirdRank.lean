module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdClassRank
public import OddZeta.V3.LegendreDependentThirdKummer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Exact third-kind increment for arbitrary lists of ordered pairs.
The marked elliptic and first-order logarithmic comparisons are the only
lower-bound inputs, both on selected independent lists.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s} {H : Submodule AlgNumbers ℂ}
    {B E : IntermediateField ℚ ℂ}
variable [∀ i, LinearOrder (J i)] [Fintype I] {G K : Type} [Group G] [Field K]
    {R : RowTheory G K}

/-- Exact algebraic rank of a selected table of actual elliptic third-kind
integrals. Points may repeat and may have torsion. The logarithm quotient
is shared by all curves, and the selection of pairs can be empty. -/
theorem Complement.rank (c : Complement g H) (t : Tests s E c.w)
    (hE : algebraicClosure ℚ ℂ ≤ E) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    (hH : ∀ x ∈ H, x ∈ E) (test : R.FixedLine) (present : RowExpansion R E c.w c.move)
    {U : Type} [Fintype U] (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (c.matrix ∘ b)))) :=
  c.geometric t hE hT hH (c.kummer test present) b

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
