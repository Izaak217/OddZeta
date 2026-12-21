module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreGeometric
public import OddZeta.V3.LegendreThirdRank
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreJoint · v3.0.0

Independence of the numerical list and both third-kind rank formulas
from the same finite geometric inputs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta

namespace Shared

variable {B : IntermediateField ℚ ℂ} {x : Fin 2 → ℂ}
    {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {D : Samples J}

/-- The geometric table and the CM tests imply the arbitrary selection
rule over the original field. Each pair is counted once, also on the
diagonal. All ordinary coordinates are retained. -/
theorem Common.selected (C : Common B x) (data : Geometry B x D)
    {L : Type} (b : L → Third.Square J) :
    Algebra.trdeg B (generated B (Third.table D gammaPair b)) =
      ↑(2 + (∑ i, (3 + 2*Fintype.card (J i))) +
        (Set.range (Third.forget ∘ b)).ncard : ℕ) := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
    Third.selected_rank C.alg C.tate C.gamma (C.legs data) b

/-- The complete square and all four complete periods have exactly
the transcendence degree asserted in formula (1). -/
theorem Common.square (C : Common B x) (data : Geometry B x D) :
    Algebra.trdeg B (generated B
      (Third.table D gammaPair (id : Third.Square J → Third.Square J))) =
        ↑(2 + ∑ i, (3 + 2*Fintype.card (J i) +
          Nat.choose (Fintype.card (J i) + 1) 2) : ℕ) := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
    Third.full_rank C.alg C.tate C.gamma (C.legs data)

/-- Complete package for one independent point family, including
ordinary coordinates and arbitrary subsets of all third-kind readings. -/
structure Joint (B : IntermediateField ℚ ℂ) (D : Samples J) : Prop where
  /-- Joint independence of the unscaled numerical entries. -/
  independent : AlgebraicIndependent B (Sum.elim D.numbers gammaPair)
  /-- Exact count for every ordered selection. -/
  selected : ∀ {L : Type} (b : L → Third.Square J),
    Algebra.trdeg B (generated B (Third.table D gammaPair b)) =
      ↑(2 + (∑ i, (3 + 2*Fintype.card (J i))) +
        (Set.range (Third.forget ∘ b)).ncard : ℕ)
  /-- The entire square, including both orientations. -/
  square : Algebra.trdeg B (generated B
    (Third.table D gammaPair (id : Third.Square J → Third.Square J))) =
      ↑(2 + ∑ i, (3 + 2*Fintype.card (J i) +
        Nat.choose (Fintype.card (J i) + 1) 2) : ℕ)

/-- The full independent-point statement from the two kinds of tests. -/
theorem Common.finish (C : Common B x) (data : Geometry B x D) : Joint B D :=
  ⟨C.joint data,fun b => C.selected data b,C.square data⟩

/-- An explicit infinite family of available finite lists. Each geometric
input receives the established arithmetic and analytic preparation data. -/
theorem Common.explicit (C : Common B x) {p : I → ℕ}
    (hp : ∀ i, (p i).Prime) (ho : ∀ i, 2 < p i)
    (f : ∀ i, J i → ℕ) (hi : ∀ i, Function.Injective (f i))
    (data : Prepared hp f → Geometry B x (samples hp f)) :
    Joint B (samples hp f) := C.finish (data (prepare hp ho f hi))

end Shared


end OddZeta.V3.Legendre

#lint+ docBlameThm
