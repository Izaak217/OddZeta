module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSamples
public import OddZeta.V3.OrdinaryMixMonomials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixFive · v3.0.0

The five-entry example with four ordinary real coefficients and the binary grid.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

/-- Four real periods and the binary grid, in the order of the example. -/
def five : Fin 5 → Coordinate :=
  ![.inr Real.pi,.inr Character.catalan,.inr (zetaReal 7),.inr phiSeven,two]

/-- These actual coefficients are in the curve-period field before any
fixed-line test. -/
theorem five_mem : Periods five := by
  intro i x he
  fin_cases i
  · have hx : Real.pi = x := Sum.inr.inj he
    rw [← hx]
    exact PeriodField.pi_mem
  · have hx : Character.catalan = x := Sum.inr.inj he
    rw [← hx,← beta_value]
    exact old_mem _
  · have hx : zetaReal 7 = x := Sum.inr.inj he
    rw [← hx,← seven_value]
    exact old_mem _
  · have hx : phiSeven = x := Sum.inr.inj he
    rw [← hx,phi_value]
    exact PeriodField.index_mem phiSlot.val.val
  · cases he

/-- Slots in the full ordinary joint list. -/
def slot : Fin 5 → Lerch.Kept ⊕ Old :=
  ![.inr none,.inr betaTwo,.inr zetaSeven,.inl phiSlot,.inr logTwo]

/-- The five formal generators are distinct. In particular the two
noncritical character slots have weights 2 and 7. -/
theorem slot_injective : Function.Injective slot := by
  have hb : Character.betaIndex 0 ≠ Character.zetaIndex 2 := by
    intro he
    have h : (2:ℕ) = 7 := congrArg Character.Index.j he
    contradiction
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [slot,betaTwo,zetaSeven,logTwo,hb,hb.symm]

/-- The exact dependence on the five free coordinates has exponents
1, 1, 1, 1 and 4, with coefficient 128/225 in the last position. -/
theorem five_initial (H : Lerch.OrdinaryConclusion) : InitialLI five := by
  refine monomial_initial H.joint slot slot_injective ![1,1,1,1,128/225] ?_
    ![1,1,1,1,4] ?_ ?_
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  intro i
  have hπ : Character.values none = (Real.pi:ℂ) := rfl
  fin_cases i <;> norm_num [five,slot,alpha_ordinary,seven_value,beta_value,
    logTwo_value,alpha_two,phi_value,hπ]

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
