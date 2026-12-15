module

import Batteries.Tactic.Lint
public import OddZeta.SearchEval
public import OddZeta.SearchCorrections
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchExecutable · v0.3.1

Exact executable front end to the denominator test and integer corrections.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Compute the minimum denominator by rational arithmetic only. -/
def minimum (n N : ℕ) : ℕ :=
  let h := ((Q n:ℚ)*row 4 n N).den
  h * shared (Q n) h

/-- The computed minimum is the mathematical quantity in the prime estimates. -/
theorem minimum_eq (n N : ℕ) : minimum n N = qmin n N := by
  simp only [minimum, row_eq]
  rfl

/-- The exact rational predicate deciding membership in the denominator list. -/
def below (n N : ℕ) : Bool := decide ((minimum n N:ℚ) ≤ limit n N)

/-- Equality cases at the rational cutoff are accepted. -/
theorem below_iff (n N : ℕ) : below n N = true ↔ (qmin n N:ℚ) ≤ limit n N := by
  simp [below, minimum_eq]

/-- Compute the corrections directly from the two integral indices and anchor. -/
def corrections (n N : ℕ) (m : ℤ) : Finset ℤ := correct (Q n) (row 4 n N) m

/-- Uniform cardinality bound on the computed correction list. -/
theorem corrections_card (n N : ℕ) (m : ℤ) : (corrections n N m).card ≤ 2 :=
  correct_card _ _ _

/-- The directly executable correction list has no false negatives under the
analytic anchor and height bounds. -/
theorem corrections_complete {n N : ℕ} (hn : 0 < n) {a m : ℤ}
    (hm : |phase n N - m| ≤ 3/4)
    (hmargin : Real.exp ((n:ℝ)/4) < (H n N:ℝ) / (8 * Real.sqrt (U n N)))
    (hcost : cost n N a ≤ Real.exp ((n:ℝ)/4)) :
    a ∈ corrections n N m := by
  rw [corrections, row_eq]
  exact correct_exp hn hm hmargin hcost

end OddZeta.Search

#lint+ docBlameThm
