module

import Batteries.Tactic.Lint
public import OddZeta.SingleRowMinimum
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchData · v0.3.1

Exact input data for the search in Appendix A.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Positive grid denominator, including the factor one half. -/
def Q (n : ℕ) : ℕ := SingleRow.base n n / 2

/-- The original seventh-order rational row. -/
noncomputable def R7 (n N : ℕ) : ℚ := Kernel.R 4 N n

/-- Reduced numerator of the scaled row. -/
noncomputable def A (n N : ℕ) : ℤ := ((Q n:ℚ) * R7 n N).num

/-- Reduced denominator of the scaled row. -/
noncomputable def H (n N : ℕ) : ℕ := ((Q n:ℚ) * R7 n N).den

/-- Part of a positive integer supported at the primes of the second. -/
def shared (D h : ℕ) : ℕ := D.gcd (h^(Nat.log 2 D + 1))

/-- Largest divisor of the grid prime to the scaled denominator. -/
noncomputable def U (n N : ℕ) : ℕ := Q n / shared (Q n) (H n N)

/-- Minimum possible reduced denominator on a grid. -/
noncomputable def qmin (n N : ℕ) : ℕ := H n N * shared (Q n) (H n N)

/-- Actual reduced denominator after correction by an arbitrary integer. -/
noncomputable def q (n N : ℕ) (a : ℤ) : ℕ := (R7 n N + (a:ℚ) / Q n).den

/-- Reduced denominator times absolute error. -/
noncomputable def cost (n N : ℕ) (a : ℤ) : ℝ :=
  (q n N a:ℝ) * |zetaReal 7 - ((R7 n N + (a:ℚ) / Q n : ℚ):ℝ)|

/-- Signed phase on the original positive grid. -/
noncomputable def phase (n N : ℕ) : ℝ := (Q n:ℝ) * (zetaReal 7 - R7 n N)

/-- Ceiling of the binary logarithm. -/
def E (n : ℕ) : ℕ := Nat.clog 2 n

/-- Exponent of the auxiliary power of two. -/
def Pstar (n : ℕ) : ℕ := E n ^ 2 + 4 * E n

/-- Binomial coefficient at the shifted start. -/
def T (n N : ℕ) : ℕ := (N + n).choose n

/-- Central binomial coefficient. -/
def B (n : ℕ) : ℕ := n.centralBinom

/-- The rational cutoff for membership in the denominator list. -/
def limit (n N : ℕ) : ℚ := 2 ^ Pstar n * (9/7)^n * Q n * ((T n N:ℚ) / B n)^4

/-- The doubled grid denominator agrees with the single-row framework. -/
theorem Q_twice (n : ℕ) : 2 * Q n = SingleRow.base n n := by
  rw [Q, Nat.mul_div_cancel']
  cases n with
  | zero => simp [SingleRow.base]
  | succ n =>
    rw [SingleRow.base, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
    exact dvd_mul_of_dvd_left (Nat.two_dvd_centralBinom_of_one_le (Nat.succ_pos n)) _

/-- Exact agreement with the positive denominator in the main theorem. -/
theorem Q_grid (n : ℕ) : Q n = Kernel.gridSize n := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Q_twice, Kernel.gridSize_twice, SingleRow.base, ← two_mul,
    ← Nat.centralBinom_eq_two_mul_choose]
  ring

/-- The grid denominator is positive at each positive order. -/
theorem Q_pos {n : ℕ} (hn : 0 < n) : 0 < Q n := Q_grid n ▸ Kernel.gridSize_pos hn

/-- The reduced scaled denominator is positive for all inputs. -/
theorem H_pos (n N : ℕ) : 0 < H n N := Rat.den_pos _

/-- Coprimality of the reduced scaled numerator and denominator. -/
theorem reduced (n N : ℕ) : IsCoprime (A n N) (H n N:ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr ((Q n:ℚ) * R7 n N).reduced

/-- Identity defining the reduced representation of the scaled row. -/
theorem scaled (n N : ℕ) : (Q n:ℚ) * R7 n N = (A n N:ℚ) / H n N :=
  (Rat.num_div_den _).symm

/-- The corrected point is exactly the one studied in the single-row theorem. -/
theorem corrected_eq (n e : ℕ) (a : ℤ) :
    R7 n (n+e) + (a:ℚ) / Q n = SingleRow.corrected 4 1 e n a := by
  rw [SingleRow.corrected, SingleRow.row, one_mul, ← Q_twice, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
  rfl

/-- The search cost agrees with the earlier single-row expression. -/
theorem cost_eq (n e : ℕ) (a : ℤ) :
    cost n (n+e) a = SingleRow.charge 4 1 e n a := by
  rw [cost, q, corrected_eq]
  rfl

end OddZeta.Search

#lint+ docBlameThm
