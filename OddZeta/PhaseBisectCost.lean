module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSolve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectCost · v0.3.1

Uniform bounds on the total number of bisection tests in all recursive calls.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Total number of midpoint tests made by the bisections at one level. -/
def tests (f : ℕ → ℚ) (q : ℕ) (L : List Segment) : ℕ :=
  (L.map fun s => (seek (test f s) q s.1 s.2).2).sum

/-- Each call at that level uses at most the prescribed fuel. -/
theorem tests_le (f : ℕ → ℚ) (q : ℕ) (L : List Segment) :
    tests f q L ≤ L.length*q := by
  induction L with
  | nil => simp [tests]
  | cons t L ih =>
    rw [tests,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (seek_cost _ _ _ _)

/-- Count all bisection tests performed along the recursion defining the partition.
This count excludes the final filter, which scans exactly two to the degree tiles. -/
def calls : ℕ → (ℕ → ℚ) → Segment → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, f, s, q => calls d (delta f) s q + tests f q (parts d (delta f) s q)

/-- Across all levels the logarithmic depth is multiplied by at most two
to the degree minus one. This estimate also holds for arbitrary callbacks. -/
theorem calls_le (d : ℕ) (f : ℕ → ℚ) (s : Segment) (q : ℕ) :
    calls d f s q + q ≤ 2^d*q := by
  induction d generalizing f with
  | zero => simp [calls]
  | succ d ih =>
    have ht := tests_le f q (parts d (delta f) s q)
    rw [parts_length] at ht
    rw [calls,pow_succ,mul_right_comm]
    have := ih (delta f)
    omega

/-- The number of midpoint tests in the exact solver, at its actual depth. -/
def midpointTests (d : ℕ) (f : ℕ → ℚ) (lo hi : ℕ) : ℕ :=
  calls d f (lo,max lo hi) (fuel lo hi)

/-- Explicit bound on all midpoint tests for a ninth-degree callback. -/
theorem midpointTests_nine (f : ℕ → ℚ) (lo hi : ℕ) :
    midpointTests 9 f lo hi ≤ 511*fuel lo hi := by
  unfold midpointTests
  have := calls_le 9 f (lo,max lo hi) (fuel lo hi)
  norm_num at this
  omega

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
