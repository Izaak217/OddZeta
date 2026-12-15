module

import Batteries.Tactic.Lint
public import OddZeta.SearchStep
public import OddZeta.SearchRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchClear · v0.3.1

Clearing of both accumulated coefficients. The two recurrences give the stronger denominator twice the seventh power of the strip lcm.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

namespace Box

/-- The stronger simultaneous factor divides the one used in Appendix A. -/
theorem smaller_dvd (b : Box) : 2*b.common^7 ∣ b.clearing :=
  Nat.mul_dvd_mul (dvd_pow_self _ (by omega : b.span+1 ≠ 0))
    (pow_dvd_pow _ (by decide : 7 ≤ 11))

/-- Each legal contribution is integral after multiplication by twice the
seventh power of the exact strip lcm. -/
theorem piece_clear {b : Box} (hb : b.Valid) {j u : ℕ} {o : Bool}
    (h : b.Legal j u o) {k : ℕ} (hk : k ≤ 1) :
    ((2*b.common^7:ℕ):ℚ) * coeff k (b.piece j u o) ∈ whole := by
  obtain ⟨h₀,h₁⟩ := transition_clear hb h.1
  have h₀' := raise_power (by decide : 5 ≤ 6) h₀
  obtain ⟨hs,ht⟩ := step_clear h
  rw [piece, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [product_zero]
    convert whole.mul_mem h₀' hs using 1
    ring
  · rw [product_one]
    convert whole.add_mem (whole.mul_mem h₁ hs) (whole.mul_mem h₀' ht) using 1
    ring

/-- All coefficients needed for reconstruction have the same stronger
common factor, independently of the target point. -/
theorem transfer_clear_small {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {k : ℕ} (hk : k ≤ 1) :
    ((2*b.common^7:ℕ):ℚ) * coeff k (b.transfer n N) ∈ whole := by
  rw [transfer, map_add, map_sum, map_sum, mul_add, mul_sum, mul_sum]
  exact whole.add_mem (whole.sum_mem fun _ hi => piece_clear hb (legal_start h hi) hk)
    (whole.sum_mem fun _ hi => piece_clear hb (legal_order h hi) hk)

/-- Clearing in the exact normalization of the manuscript. -/
theorem transfer_clear {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {k : ℕ} (hk : k ≤ 1) :
    (b.clearing:ℚ) * coeff k (b.transfer n N) ∈ whole :=
  more b.smaller_dvd (transfer_clear_small hb h hk)

/-- The integer targeted by each of the two decoding rounds. -/
noncomputable def digit (b : Box) (n N k : ℕ) : ℤ :=
  ((b.clearing:ℚ) * coeff k (b.transfer n N)).num

/-- Exact equality of the decoded integer and the cleared coefficient. -/
theorem digit_eq {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {k : ℕ} (hk : k ≤ 1) :
    (b.digit n N k:ℚ) = b.clearing * coeff k (b.transfer n N) := by
  obtain ⟨z,hz⟩ := transfer_clear hb h hk
  change (z:ℚ) = _ at hz
  rw [digit, ← hz]
  simp

end Box

end OddZeta.Search

#lint+ docBlameThm
