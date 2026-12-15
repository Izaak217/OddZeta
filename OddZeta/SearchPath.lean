module

import Batteries.Tactic.Lint
public import OddZeta.SearchBox
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchPath · v0.3.1

A formal-series description of every path from a lower corner to an arbitrary point of its box.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel PowerSeries

/-- Quotient of consecutive normalized kernels when increasing the start. -/
noncomputable def startRatio (j u : ℕ) : ℚ⟦X⟧ :=
  D u ^ 4 * pole (u+(j+1)) ^ 4

/-- Quotient of consecutive normalized kernels when increasing the order. -/
noncomputable def orderRatio (j u : ℕ) : ℚ⟦X⟧ :=
  C (ratio j) * pole (u+(j+1)) ^ 4

/-- Start ratio identity, proved by cancellation of the next order factor. -/
theorem kernel_start (j : ℕ) {u : ℕ} (hu : 0 < u) :
    kernel j u * startRatio j u = kernel j (u+1) := by
  have he := F_first j hu
  rw [F_succ] at he
  rw [kernel, kernel, startRatio]
  have hn : ((j+1:ℕ):ℚ⟦X⟧)^4 ≠ 0 := by
    intro hz
    have hh := congrArg PowerSeries.constantCoeff hz
    rw [map_pow, map_natCast, map_zero] at hh
    exact (by positivity : ((j+1:ℕ):ℚ)^4 ≠ 0) hh
  apply mul_left_cancel₀ hn
  linear_combination C (Z j)⁻¹ * he

/-- Order ratio identity. -/
theorem kernel_order (j u : ℕ) : kernel j u * orderRatio j u = kernel (j+1) u := by
  rw [kernel_succ, orderRatio]
  ring

/-- The two possible step multipliers before multiplying by the current kernel. -/
noncomputable def step (j u : ℕ) (order : Bool) : ℚ⟦X⟧ :=
  if order then C (((4*j+2:ℕ):ℚ)⁻¹) * quadratic j u else 2*D u+j

/-- Coefficient identity for the start multiplier. -/
theorem start_step (k j : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff k (kernel j u * step j u false) = scale k * (R k (u+1) j - R k u j) := by
  rw [step, ite_eq_right (by decide), kernel, mul_assoc, mul_comm (F j u), ← G,
    coeff_C_mul, ← Den.step_start k j hu]
  have hz := Z_ne j
  field_simp

/-- Coefficient identity for the order multiplier. -/
theorem next_step (k j u : ℕ) :
    coeff k (kernel j u * step j u true) = scale k * (R k u (j+1) - R k u j) := by
  rw [step, ite_eq_left rfl, mul_comm, mul_assoc, coeff_C_mul, ← order_step]
  field_simp

/-- A product of start ratios connects exactly the chosen starts. -/
theorem start_chain (j : ℕ) {u : ℕ} (hu : 0 < u) (t : ℕ) :
    kernel j u * (∏ i ∈ range t, startRatio j (u+i)) = kernel j (u+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, ← mul_assoc, ih, kernel_start _ (by omega), ← Nat.add_assoc]

/-- A product of order ratios connects exactly the chosen orders. -/
theorem order_chain (j u t : ℕ) :
    kernel j u * (∏ i ∈ range t, orderRatio (j+i) u) = kernel (j+t) u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, ← mul_assoc, ih, kernel_order, ← Nat.add_assoc]

namespace Box

/-- Relative kernel at an arbitrary point, taking start steps first. -/
noncomputable def transition (b : Box) (j u : ℕ) : ℚ⟦X⟧ :=
  (∏ i ∈ range (u-b.left), startRatio b.lo (b.left+i)) *
    ∏ i ∈ range (j-b.lo), orderRatio (b.lo+i) u

/-- The product of the two chains realizes the exact normalized ratio. -/
theorem transition_eq {b : Box} (hb : b.Valid) {j u : ℕ} (hj : b.lo ≤ j)
    (hu : b.left ≤ u) : kernel b.lo b.left * b.transition j u = kernel j u := by
  rw [transition, ← mul_assoc, start_chain _ hb.2.2.1, Nat.add_sub_of_le hu,
    order_chain, Nat.add_sub_of_le hj]

/-- Contribution to the accumulated formal series from a single step. -/
noncomputable def piece (b : Box) (j u : ℕ) (order : Bool) : ℚ⟦X⟧ :=
  b.transition j u * step j u order

/-- Coefficients are accumulated along the start chain and then the order chain. -/
noncomputable def transfer (b : Box) (n N : ℕ) : ℚ⟦X⟧ :=
  (∑ i ∈ range (N-b.left), b.piece b.lo (b.left+i) false) +
    ∑ i ∈ range (n-b.lo), b.piece (b.lo+i) N true

/-- The formal-series transfer identity at every degree. -/
theorem transfer_eq {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N) (k : ℕ) :
    coeff k (kernel b.lo b.left * b.transfer n N) =
      scale k * (R k N n - R k b.left b.lo) := by
  have hs : (∑ i ∈ range (N-b.left),
      coeff k (kernel b.lo b.left * b.piece b.lo (b.left+i) false)) =
      scale k * (R k N b.lo - R k b.left b.lo) := by
    have he := sum_range_sub (fun i => R k (b.left+i) b.lo) (N-b.left)
    rw [Nat.add_sub_of_le h.2.2.1, Nat.add_zero] at he
    rw [← he, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [piece, ← mul_assoc, transition_eq hb le_rfl (by omega), start_step _ _
      (hb.2.2.1.trans_le (Nat.le_add_right _ _)), ← Nat.add_assoc]
  have ho : (∑ i ∈ range (n-b.lo),
      coeff k (kernel b.lo b.left * b.piece (b.lo+i) N true)) =
      scale k * (R k N n - R k N b.lo) := by
    have he := sum_range_sub (fun i => R k N (b.lo+i)) (n-b.lo)
    rw [Nat.add_sub_of_le h.1, Nat.add_zero] at he
    rw [← he, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [piece, ← mul_assoc, transition_eq hb (by omega) h.2.2.1, next_step, ← Nat.add_assoc]
  rw [transfer, mul_add, mul_sum, mul_sum, map_add, map_sum, map_sum, hs, ho]
  ring

end Box

end OddZeta.Search

#lint+ docBlameThm
