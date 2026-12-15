module

import Batteries.Tactic.Lint
public import OddZeta.SearchBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchHeight · v0.3.1

The exact height input to both Euclidean recovery rounds.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open PowerSeries

namespace Box

/-- Both coefficients of the full relative series satisfy the path-length bound. -/
theorem transfer_bound {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {k : ℕ} (hk : k ≤ 1) :
    |coeff k (b.transfer n N)| ≤ (b.span:ℚ) * b.large * (1+4*b.span) := by
  let L := (b.large:ℚ) * (1+4*b.span)
  have hL : 0 ≤ L := by unfold L; positivity
  have hc : N-b.left + (n-b.lo) ≤ b.span := by
    unfold span
    unfold Inside at h
    omega
  rw [transfer, map_add, map_sum, map_sum]
  apply (abs_add_le _ _).trans
  refine (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
      (fun _ hi => piece_bound hb (legal_start h hi) hk)))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
      (fun _ hi => piece_bound hb (legal_order h hi) hk)))).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← add_mul, ← Nat.cast_add, mul_assoc (b.span:ℚ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hL

/-- Each recovered integer has absolute value at most the common height. -/
theorem digit_abs {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {k : ℕ} (hk : k ≤ 1) : |b.digit n N k| ≤ (b.height:ℤ) := by
  have he : |(b.digit n N k:ℚ)| ≤ (b.height:ℚ) := by
    rw [digit_eq hb h hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg b.clearing), height]
    push_cast
    exact mul_le_mul_of_nonneg_left ((transfer_bound hb h hk).trans
      (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)
  exact_mod_cast he

/-- Squared version matching the integer-only test in the decoder. -/
theorem digit_bound {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {k : ℕ} (hk : k ≤ 1) :
    (b.digit n N k)^2 ≤ (b.height:ℤ)^2 :=
  sq_le_sq.mpr ((digit_abs hb h hk).trans (le_abs_self _))

end Box

end OddZeta.Search

#lint+ docBlameThm
