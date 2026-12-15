module

import Batteries.Tactic.Lint
public import OddZeta.SearchBox
public import OddZeta.SearchCarry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchFrame · v0.3.1

Exact lcm divisibility on a rectangle and the two endpoint sums for a logarithmic derivative.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel.Den

/-- Four times the reciprocal sum over the positive pole interval. -/
def firstLog (j u : ℕ) : ℚ := 4 * ∑ i ∈ range (j+1), 1 / ((u+i:ℕ):ℚ)

/-- Difference of two partial sums, using a zero term at the formal index zero. -/
theorem firstLog_eq (j u : ℕ) :
    firstLog j u = 4 * ((∑ i ∈ range (u+j+1), 1/(i:ℚ)) -
      ∑ i ∈ range u, 1/(i:ℚ)) := by
  rw [firstLog, Nat.add_assoc, sum_range_add (fun i => 1 / (i:ℚ)) u (j+1),
    add_sub_cancel_left]

/-- Difference of two harmonic prefixes involves only their intervening strip. -/
theorem clear_harmonic {a b D : ℕ} (ha : 0 < a) (hb : a ≤ b)
    (hd : ∀ i, a ≤ i → i < b → i ∣ D) :
    (D:ℚ) * ((∑ i ∈ range b, 1/(i:ℚ)) - ∑ i ∈ range a, 1/(i:ℚ)) ∈ whole := by
  have he := sum_range_add (fun i => 1 / (i:ℚ)) a (b-a)
  rw [Nat.add_sub_of_le hb] at he
  rw [he, add_sub_cancel_left, mul_sum]
  apply whole.sum_mem
  intro i hi
  rw [mul_one_div]
  have := mem_range.mp hi
  exact quotient_whole (by omega) (hd _ (by omega) (by omega))

namespace Box

/-- The full doubled denominator at a later corner costs at most five
powers of the exact common lcm, simultaneously at all primes. -/
theorem base_dvd {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    SingleRow.base j u ∣ b.common^5 * SingleRow.base b.lo b.left := by
  have hc : (j+j).choose j ∣ b.common * (b.lo+b.lo).choose b.lo := by
    apply choose_dvd h.1 h.1 (common_pos hb)
    intro a hl hr
    exact double_dvd (by omega) (by have := h.2.1; omega)
  have hu : u * (j+u).choose j ∣ b.common * (b.left * (b.lo+b.left).choose b.lo) := by
    apply shifted_dvd h.1 h.2.2.1 hb.2.2.1 (common_pos hb)
    intro a hl hr
    exact sum_dvd hl (hr.trans (Nat.add_le_add h.2.1 h.2.2.2))
  refine (Nat.mul_dvd_mul hc (pow_dvd_pow_of_dvd hu 4)).trans (dvd_of_eq ?_)
  unfold SingleRow.base
  ring

/-- Absolute ratio of the rational signed bases is the ratio of the
corresponding positive integers. -/
theorem signed_abs (j u : ℕ) :
    |SingleRow.signedBase j u| = (SingleRow.base j u:ℚ)/2 := by
  rw [SingleRow.signedBase, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0:ℚ) < 2)]

/-- Every signed base is nonzero at a positive start. -/
theorem signed_ne (j : ℕ) {u : ℕ} (hu : 0 < u) : SingleRow.signedBase j u ≠ 0 := by
  rw [← abs_ne_zero, signed_abs]
  have := SingleRow.base_pos j hu
  positivity

/-- Clearing of a signed ratio of the normalized constant terms. -/
theorem clear_ratio {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    (b.common:ℚ)^5 * (SingleRow.signedBase b.lo b.left / SingleRow.signedBase j u) ∈ whole := by
  have hu := hb.2.2.1.trans_le h.2.2.1
  have hd := quotient_whole (SingleRow.base_pos j hu).ne' (base_dvd hb h)
  rw [Nat.cast_mul, Nat.cast_pow] at hd
  have he : |(b.common:ℚ)^5 *
      (SingleRow.signedBase b.lo b.left / SingleRow.signedBase j u)| ∈ whole := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b.common:ℚ)^5), abs_div,
      signed_abs, signed_abs, div_div_div_cancel_right₀ (by norm_num : (2:ℚ) ≠ 0),
      ← mul_div_assoc]
    exact hd
  rcases le_total 0 ((b.common:ℚ)^5 *
    (SingleRow.signedBase b.lo b.left / SingleRow.signedBase j u)) with hs | hs
  · rwa [abs_of_nonneg hs] at he
  · rw [abs_of_nonpos hs] at he
    simpa only [neg_neg] using whole.neg_mem he

/-- The logarithmic derivative of the ratio needs only one additional lcm. -/
theorem clear_log {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    (b.common:ℚ) * (firstLog j u - firstLog b.lo b.left) ∈ whole := by
  have ha := clear_harmonic (D := b.common) (Nat.succ_pos (b.left+b.lo))
    (show b.left+b.lo+1 ≤ u+j+1 by unfold Inside at h; omega)
    (fun a hl hr => sum_dvd (by omega) (by unfold Inside at h; omega))
  have hc := clear_harmonic (D := b.common) hb.2.2.1 h.2.2.1
    (fun a hl hr => left_dvd hl (hr.trans_le h.2.2.2))
  rw [firstLog_eq, firstLog_eq]
  have he := whole.mul_mem (whole_nat 4) (whole.sub_mem ha hc)
  rw [Nat.cast_ofNat] at he
  convert he using 1
  ring

end Box

end OddZeta.Search

#lint+ docBlameThm
