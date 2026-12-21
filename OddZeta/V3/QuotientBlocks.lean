module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientDifferences
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBlocks · v3.0.0

A parity block is a weighted sum of translates of two scalar polynomials.
The scaled differences remain continuous even at zero spacing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n : ℕ} {v : Vector s ℝ} {u a b : ℝ}

/-- A finite block of translated axes at fixed spacing. -/
def block (n : ℕ) (A B : ℕ → ℝ) (v : Vector s ℝ) (u : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range n, (poly (A i) (B i) v).eval (pos u (j+i))

/-- Extract the kth divided difference of a parity block. -/
def jet (n : ℕ) (A B : ℕ → ℝ) (v : Vector s ℝ) (u : ℝ) (ε k : ℕ) : ℝ :=
  ∑ i ∈ range n, divided s k (poly (A i) (B i) v) u ((ε : ℝ) + i - 1)

/-- A finite sum of projections is the projection onto the sum of the axes. -/
theorem sum_poly (A B : ℕ → ℝ) (v : Vector s ℝ) (n : ℕ) :
    ∑ i ∈ range n, poly (A i) (B i) v =
      poly (∑ i ∈ range n, A i) (∑ i ∈ range n, B i) v := by
  unfold poly
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← map_sum]
  simp only [part, sum_add_distrib, sum_mul]

/-- Above zero spacing, the scaled difference comes from the actual rows. -/
theorem jet_eq (hs : 0 < s) (hu : u ≠ 0) (A B : ℕ → ℝ) (v : Vector s ℝ) (n ε k : ℕ) :
    jet n A B v u ε k = ∑ j ∈ range (k+1),
      diff k j * (block n A B v u (2*j+ε) / u^k) := by
  apply mul_left_cancel₀ (pow_ne_zero k hu)
  rw [jet, mul_sum]
  simp_rw [divided_eq (degree_poly hs _ _ _)]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm (u^k), mul_div_cancel₀ _ (pow_ne_zero k hu), block, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold pos
  push_cast
  ring_nf

/-- At zero spacing the sum of the axes contributes its kth Taylor coefficient. -/
theorem jet_zero (A B : ℕ → ℝ) (v : Vector s ℝ) (n ε : ℕ) {k : ℕ} (hk : k < s) :
    jet n A B v 0 ε k =
      (taylor 1 (poly (∑ i ∈ range n, A i) (∑ i ∈ range n, B i) v)).coeff k := by
  rw [← sum_poly, map_sum, finsetSum_coeff]
  simp only [jet, divided_zero hk]

/-- If the other taps vanish, a direct block reduces to the unshifted projection. -/
theorem block_single {A B : ℕ → ℝ}
    (hc : ∀ i, i ≠ 0 → A i = 0 ∧ B i = 0) (v : Vector s ℝ) (u : ℝ) (n j : ℕ) :
    block n A B v u j =
      (poly (∑ i ∈ range n, A i) (∑ i ∈ range n, B i) v).eval (pos u j) := by
  rw [← sum_poly, eval_finsetSum, block]
  apply sum_congr rfl
  intro i _
  rcases eq_or_ne i 0 with h|h
  · rw [h, Nat.add_zero]
  simp [poly, part, (hc i h).1, (hc i h).2]


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
