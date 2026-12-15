module

import Batteries.Tactic.Lint
public import OddZeta.SearchFrame
public import OddZeta.SingleRowMonotone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchLogBound · v0.3.1

Uniform bounds on the logarithmic derivative of a kernel quotient without differentiation of real series.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- A positive-index strip of length at most J contributes between zero and J. -/
theorem harmonic_bound {a b J : ℕ} (ha : 0 < a) (hb : a ≤ b) (hj : b-a ≤ J) :
    0 ≤ (∑ i ∈ range b, 1/(i:ℚ)) - ∑ i ∈ range a, 1/(i:ℚ) ∧
    (∑ i ∈ range b, 1/(i:ℚ)) - (∑ i ∈ range a, 1/(i:ℚ)) ≤ J := by
  have he := sum_range_add (fun i => 1 / (i:ℚ)) a (b-a)
  rw [Nat.add_sub_of_le hb] at he
  rw [he, add_sub_cancel_left]
  constructor
  · exact sum_nonneg (fun _ _ => by positivity)
  · apply le_trans (b := ∑ _i ∈ range (b-a), (1:ℚ))
    · apply sum_le_sum
      intro i _
      exact (div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ a+i by omega)))
    · simpa using (Nat.cast_le (α := ℚ)).mpr hj

namespace Box

/-- Both endpoint strips fit inside the full number of steps. -/
theorem log_bound {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    |firstLog j u - firstLog b.lo b.left| ≤ 4 * (b.span:ℚ) := by
  unfold Inside at h
  have ha := harmonic_bound (J := b.span) (Nat.succ_pos (b.left+b.lo))
    (show b.left+b.lo+1 ≤ u+j+1 by omega) (by unfold span; omega)
  have hc := harmonic_bound (J := b.span) hb.2.2.1 (show b.left ≤ u by omega)
    (by unfold span; omega)
  rw [firstLog_eq, firstLog_eq, abs_le]
  constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]

/-- The unsigned grid is nondecreasing in both order and start. -/
theorem base_le {b : Box} {j u : ℕ} (h : b.Inside j u) :
    SingleRow.base b.lo b.left ≤ SingleRow.base j u := by
  unfold SingleRow.base
  exact Nat.mul_le_mul (SingleRow.choose_pair_mono h.1 h.1) (Nat.pow_le_pow_left
    (Nat.mul_le_mul h.2.2.1 (SingleRow.choose_pair_mono h.1 h.2.2.1)) _)

/-- The modulus of the signed constant ratio is at most one. -/
theorem ratio_le {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    |SingleRow.signedBase b.lo b.left / SingleRow.signedBase j u| ≤ 1 := by
  rw [abs_div, signed_abs, signed_abs, div_div_div_cancel_right₀ (by norm_num : (2:ℚ) ≠ 0)]
  have hu := SingleRow.base_pos j (hb.2.2.1.trans_le h.2.2.1)
  rw [div_le_one (by positivity)]
  exact_mod_cast base_le h

end Box

end OddZeta.Search

#lint+ docBlameThm
