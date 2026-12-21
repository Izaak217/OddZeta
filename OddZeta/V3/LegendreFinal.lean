module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreJoint
public import OddZeta.V3.LegendreThirdUpper
public import OddZeta.V3.CMPeriods
public import OddZeta.V3.LegendreActualRank
public import OddZeta.V3.LegendreRelationIff
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreFinal · v3.0.0

The finite Legendre theorems, including both actual Gamma constants
and the changes from the two pure CM periods.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta Shared

variable {B : IntermediateField ℚ ℂ}

/-- The two actual CM path periods supply the common coefficient input
using the CM finite tests alone, with both changes of coordinates
proved at the indicated Gamma arguments. -/
theorem cm_common (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (cm : ∀ N, Nonempty (CM.Cover B CM.periods N)) :
    Common B CM.periods := by
  have hp := B.mul_mem (half_pi_mem hB hT) (show (2:ℂ) ∈ B by exact_mod_cast B.natCast_mem 2)
  rw [div_mul_cancel₀ _ two_ne_zero] at hp
  exact ⟨hB,hT,cm,CM.period_algebraic hp,CM.gamma_algebraic hp⟩

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)]

/-- All three kinds on independent point lists. The conclusion contains
the independence statement, the arbitrary unordered selection rule
and the full-square rank. Coefficient tests use the pure CM periods. -/
theorem three_kinds (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (cm : ∀ N, Nonempty (CM.Cover B CM.periods N))
    (data : Geometry B CM.periods D) : Joint B D :=
  (cm_common hB hT cm).finish data

/-- Only the first and second kinds, now on arbitrary lists. The
geometric tests are needed only on the automatically selected basis.
The ordinary list contains both complementary complete values too. -/
theorem two_kinds (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (cm : ∀ N, Nonempty (CM.Cover B CM.periods N))
    (data : OnBasis B CM.periods D.select) :
    Algebra.trdeg B (generated B (D.complete gammaPair)) =
      ↑(2 + ∑ i, (3 + 2*pointRank (D.hm i) (D.t i)) : ℕ) :=
  (cm_common hB hT cm).ordinary D data


/-- For arbitrary lists, with no geometric tests needed, a bound is
obtained by reducing only the first two kinds to the true marked ranks.
The third-kind labels are counted on the original lists. -/
theorem arbitrary_bound (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) {L : Type} (b : L → Third.Square J) :
    Algebra.trdeg B (generated B (Third.table D gammaPair b)) ≤
      ↑(2 + (∑ i, (3 + 2*pointRank (D.hm i) (D.t i))) +
        (Set.range (Third.forget ∘ b)).ncard : ℕ) := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
    Third.upper_bound D hB hT gammaPair b

/-- Explicit families at distinct odd primes. The input to the
geometric realization receives the verified independent-point,
separation, finite extension and period-comparison preparation. -/
theorem explicit_three_kinds {p : I → ℕ}
    (hp : ∀ i, (p i).Prime) (ho : ∀ i, 2 < p i) (hd : Function.Injective p)
    (f : ∀ i, J i → ℕ) (hi : ∀ i, Function.Injective (f i))
    (hB : algebraicClosure ℚ ℂ ≤ B) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (cm : ∀ N, Nonempty (CM.Cover B CM.periods N))
    {isCM : WeierstrassCurve ℚ → Prop}
    {isogenous : WeierstrassCurve ℚ → WeierstrassCurve ℚ → Prop}
    (crit : Criteria isCM isogenous)
    (data : (∀ i, ¬isCM (curve (p i))) →
      (∀ i j, i ≠ j → ¬isogenous (curve (p i)) (curve (p j))) →
      Prepared hp f → Geometry B CM.periods (samples hp f)) :
    Joint B (samples hp f) := by
  apply (cm_common hB hT cm).explicit hp ho f hi
  intro H
  obtain ⟨hn,hs⟩ := H.separate isCM isogenous crit
  exact data hn (fun i j hij => hs i j (hd.ne hij)) H


end OddZeta.V3.Legendre

#lint+ docBlameThm
