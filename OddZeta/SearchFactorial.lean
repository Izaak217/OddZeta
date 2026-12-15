module

import Batteries.Tactic.Lint
public import OddZeta.SearchSplitCost
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchFactorial · v0.3.1

Balanced factorial quotients for the binomials, grid and rational cutoff in the final verification.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

/-- A scalar factor in the denominator channel of the balanced tree. -/
def scalar (j : ℕ) : Node := ⟨j+1,fun _ => 0,fun _ => 0⟩

/-- Evaluation by a balanced product rather than Pascal recursion. -/
def factorial (n : ℕ) : ℕ := (product scalar n).d

/-- The product in the denominator channel is exact. -/
theorem factorial_eq (n : ℕ) : factorial n = n.factorial := by
  let P := fun j n (v : Node) => v.d = ∏ i ∈ range n, (j+i+1)
  have he : P 0 n (product scalar n) := by
    apply product_spec (P := P)
    · intro j
      simp [P,unit]
    · intro j
      simp [P,scalar]
    · intro j h k v w hv hw
      unfold P at *
      rw [join,prod_range_add,hv,hw]
      simp only [Nat.add_assoc]
  simpa only [factorial,P,Nat.zero_add,prod_range_add_one_eq_factorial] using he

/-- A separate balanced subtree produces each required binomial. -/
def choose (u n : ℕ) : ℕ := factorial (u+n) / (factorial n * factorial u)

/-- Correctness of all the binomial quotients. -/
theorem choose_eq (u n : ℕ) : choose u n = (u+n).choose n := by
  rw [choose,factorial_eq,factorial_eq,factorial_eq,
    Nat.choose_eq_factorial_div_factorial (Nat.le_add_left _ _),Nat.add_sub_cancel_right]

/-- Positive grid denominator implemented with balanced products. -/
def grid (n : ℕ) : ℕ :=
  let t := choose n n
  t*(n*t)^4/2

/-- Exact agreement with the given grid. -/
theorem grid_eq (n : ℕ) : grid n = Q n := by
  simp only [grid,choose_eq,Q,SingleRow.base]

/-- Threshold using the shared balanced binomial routine. -/
def cutoff (n u : ℕ) : ℚ :=
  let t := choose n n
  2^Pstar n * (9/7)^n * (grid n:ℚ) * ((choose u n:ℚ)/t)^4

/-- The cutoff preserves equality at the boundary. -/
theorem cutoff_eq (n u : ℕ) : cutoff n u = limit n u := by
  simp only [cutoff,choose_eq,grid_eq,limit,T,B,Nat.centralBinom,two_mul]

/-- All factorial tree levels needed for n ≤ 2X and u ≤ 6X fit the
same level budget as a complete row matrix. -/
theorem factorial_level {n X : ℕ} (hx : 0 < X) (hn : n ≤ 8*X) (t : ℕ) :
    layer scalar (E n) 0 n t ≤ Work.rowWidth 12 X := by
  have h : Leaves scalar 0 n (E X+3) := by
    intro j _ hj
    have h₁ := cap_bound X
    refine ⟨?_,fun _ _ => ?_⟩
    · change ((j+1:ℕ):ℤ) ≤ cap X
      omega
    · simp only [scalar,abs_zero]; constructor <;> positivity
  have hc : max 1 n ≤ 8*X := by omega
  have hh := layer_bound (d := E n) h (Nat.le_pow_clog (by decide) _) t
  refine hh.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)).trans ?_)
  unfold Work.rowWidth
  nlinarith

end Split

end OddZeta.Search

#lint+ docBlameThm
