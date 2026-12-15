module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSearch
public import OddZeta.PhaseBisectCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectBudget · v0.3.1

Concrete bounds for compressed answer size, continued-fraction depth and midpoint tests.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

namespace Signal

/-- Number of output tiles at one label. -/
theorem sections_length (f : Signal) (X q : ℕ) (a j : ℤ) :
    (f.sections X q a j).length ≤ 512 :=
  solve_length 9 _ _ _

/-- Sum the tile bound over all labels. -/
theorem pieces_length (f : Signal) (X q : ℕ) (a : ℤ) :
    (f.pieces X q a).tiles.length ≤ (f.labels q).length * 512 := by
  simp only [pieces]
  induction f.labels q with
  | nil => simp
  | cons j L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    have := f.sections_length X q a j
    omega

/-- The compressed representation grows linearly in the label bound. -/
theorem fast_length (f : Signal) (X : ℕ) :
    ((f.fast X).tiles.length:ℚ) ≤ (2*f.width+1)*512 := by
  let qa := approximate X f.α
  have h := f.pieces_length X qa.1 qa.2
  have he : ((f.fast X).tiles.length:ℚ) ≤ ((f.labels qa.1).length:ℚ)*512 := by
    exact_mod_cast h
  exact he.trans (mul_le_mul_of_nonneg_right (f.labels_length _) (by norm_num))

/-- Actual number of midpoint tests in the solver at one label. -/
def probes (f : Signal) (X q : ℕ) (a j : ℤ) : ℕ :=
  midpointTests 9 (f.score q a j) (after X q a j) (after (2*X) q a j)

/-- One line search needs only logarithmically many midpoint tests. -/
theorem probes_le (f : Signal) (X q : ℕ) (a j : ℤ) :
    f.probes X q a j ≤ 511 * Nat.clog 2 (2*X+1) :=
  (midpointTests_nine _ _ _).trans (Nat.mul_le_mul_left _ (window_depth _ _ _ _))

/-- Number of midpoint tests aggregated over all labels. -/
def allProbes (f : Signal) (X : ℕ) : ℕ :=
  let qa := approximate X f.α
  ((f.labels qa.1).map (f.probes X qa.1 qa.2)).sum

/-- Bound on the entire bisection component, independent of the slope and intercept. -/
theorem probes_bound (f : Signal) (X : ℕ) :
    (f.allProbes X:ℚ) ≤ (2*f.width+1)*(511*Nat.clog 2 (2*X+1)) := by
  let qa := approximate X f.α
  have hs (L : List ℤ) : (L.map (f.probes X qa.1 qa.2)).sum ≤
      L.length*(511*Nat.clog 2 (2*X+1)) := by
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (f.probes_le _ _ _ _)
  have he : (f.allProbes X:ℚ) ≤ ((f.labels qa.1).length:ℚ)*(511*Nat.clog 2 (2*X+1)) := by
    exact_mod_cast hs (f.labels qa.1)
  exact he.trans (mul_le_mul_of_nonneg_right (f.labels_length _) (by positivity))

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
