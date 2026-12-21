module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreOrdinaryLower
public import OddZeta.V3.PeriodLegendre
public import OddZeta.V3.LegendreGammaPair
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreOrdinary · v3.0.0

The ordinary integral theorem for arbitrary dependent lists with the
two shared Gamma values and geometric tests only on a subfamily.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta Period Elliptic
open scoped Classical

namespace Samples

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)] {D : Samples J}
    {B : IntermediateField ℚ ℂ} [Fintype I] [∀ i, Fintype (J i)]

/-- The fixed-line geometric tests needed only for the independent
sublist. The actual marked point independence is a premise to the
geometric input and is proved by the selection theorem. -/
def Selection.Tests (s : D.Selection) (B : IntermediateField ℚ ℂ) : Prop :=
  (∀ i, IndependentModTorsion (fun j : s.S i => Forms.Abel.marked (D.hm i) (D.t i j))) →
    ∀ N (d : Slice I (Period.Affine (fun i => s.S i)) N →
      (generated B gammaPair).restrictScalars ℚ),
        Nonempty (GeometricTest (D.restrict s.S).M (pathValues (D.restrict s.S)) N d)

/-- Arbitrary finite point lists, all four complete values and both
ordinary path values. The trdeg is two Gamma entries plus three per
curve plus twice the rational rank of each marked list. -/
theorem Selection.geometric (s : D.Selection) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) (hg : AlgebraicIndependent B gammaPair)
    (data : s.Tests B) :
    Algebra.trdeg B (generated B (D.complete gammaPair)) =
      ↑(2 + ∑ i, (3 + 2*pointRank (D.hm i) (D.t i)) : ℕ) := by
  let L := generated B gammaPair
  have hL : algebraicClosure ℚ ℂ ≤ L.restrictScalars ℚ :=
    fun _ hx => L.algebraMap_mem (⟨_,hB hx⟩ : B)
  have ht : 2*(Real.pi:ℂ)*Complex.I ∈ L.restrictScalars ℚ :=
    L.algebraMap_mem (⟨_,hT⟩ : B)
  have hi := joint_legendre (D.restrict s.S) hL ht (data s.points)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using s.rank hB hT hg hi

/-- Canonical basis choice for the complete theorem. -/
theorem ordinary_geometric (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) (hg : AlgebraicIndependent B gammaPair)
    (data : D.select.Tests B) :
    Algebra.trdeg B (generated B (D.complete gammaPair)) =
      ↑(2 + ∑ i, (3 + 2*pointRank (D.hm i) (D.t i)) : ℕ) :=
  D.select.geometric hB hT hg data

end Samples


end OddZeta.V3.Legendre

#lint+ docBlameThm
