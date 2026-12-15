module

import Batteries.Tactic.Lint
public import OddZeta.SearchVector
public import OddZeta.SearchCandidates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCorrections · v0.3.1

Recovery of all small-error corrections using rational and integer data alone.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Executable correction list from the positive grid denominator, the
uncorrected rational value and an integral anchor. -/
def correct (D : ℕ) (R : ℚ) (m : ℤ) : Finset ℤ :=
  let W := D * R
  let L := D / shared D W.den
  candidates L (solve W.num W.den L) m

/-- At most two integers are returned for each starting point. -/
theorem correct_card (D : ℕ) (R : ℚ) (m : ℤ) : (correct D R m).card ≤ 2 :=
  candidates_card _ _ _

/-- The list contains every solution below the sharp height margin, with the
larger threshold determined by U rather than by the full grid denominator. -/
theorem correct_complete {n N : ℕ} (hn : 0 < n) {a m : ℤ}
    (hm : |phase n N - m| ≤ 3/4)
    (hcost : cost n N a < (H n N:ℝ) / (8 * Real.sqrt (U n N))) :
    a ∈ correct (Q n) (R7 n N) m := by
  change a ∈ candidates (U n N) (beta n N) m
  by_cases ha : a = m
  · rw [ha]
    exact anchor_mem _ _ _
  obtain ⟨ht,hz⟩ := vector_short hn hm ha hcost
  exact candidates_complete (by exact_mod_cast multiplier_pos hn N a)
    (multiplier_dvd hn N a m) ht hz

/-- All solutions of the original exponential cutoff are recovered as soon
as the analytic height margin and the anchor estimate hold. -/
theorem correct_exp {n N : ℕ} (hn : 0 < n) {a m : ℤ}
    (hm : |phase n N - m| ≤ 3/4)
    (hmargin : Real.exp ((n:ℝ)/4) < (H n N:ℝ) / (8 * Real.sqrt (U n N)))
    (hcost : cost n N a ≤ Real.exp ((n:ℝ)/4)) :
    a ∈ correct (Q n) (R7 n N) m := correct_complete hn hm (hcost.trans_lt hmargin)

end OddZeta.Search

#lint+ docBlameThm
