module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFrame
public import OddZeta.Arithmetic

/-! # OddZeta.SingleRowShort · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- Both the linear start steps and the final quadratic order step are put
over 4j+2. The order step occurs at t = A, with y = Aj+e+t. -/
def coefficient (A t j y : ℕ) : ℕ :=
  if t = A then 2*(y-1)^2 + 6*(j+1)*(y-1) + 5*(j+1)^2
  else (4*j+2) * (j+2*y)

/-- One summand of the difference after putting the start shift into the
binomial factors. The initial factor is twice Q, as is the denominator base. -/
def piece (A n e j t : ℕ) : ℚ :=
  let y := A*j+e+t
  (base n (A*n) : ℚ) * coefficient A t j y / ((base j y * (4*j+2) : ℕ) : ℚ)

/-- One complete order increment, including the A start steps. -/
def column (A n e j : ℕ) : ℚ := ∑ t ∈ range (A+1), piece A n e j t

/-- The signed short numerator before the positive local coefficient is attached.
The offset i equals j−n in the manuscript. -/
def short (A n h e : ℕ) : ℚ :=
  ∑ i ∈ range h, (-1 : ℚ)^i * column A n e (n+i)

/-- The local quadratic agrees with the kernel's WZ certificate. -/
theorem coefficient_order {y : ℕ} (hy : 0 < y) (A j : ℕ) :
    (coefficient A A j y : ℚ) = cert ((j:ℚ)+1) y := by
  rw [coefficient, ite_eq_left rfl, cert_shifted]
  push_cast [Nat.cast_sub hy]
  rfl

/-- The same integral multiplier clears each summand separately. -/
theorem clear_piece {A n h i t : ℕ} (hA : 0 < A) (hn : 0 < n) (hi : i < h)
    (ht : t ≤ A) (e : ℕ) :
    (clearing A n h e : ℚ) * piece A n e (n+i) t ∈ whole := by
  have hy : 0 < A*(n+i)+e+t := by positivity
  have hd := Nat.mul_ne_zero (base_pos (n+i) hy).ne' (show 4*(n+i)+2 ≠ 0 by omega)
  have hc := quotient_whole hd (shifted_dvd hA hi ht e)
  rw [Nat.cast_mul] at hc
  unfold piece
  dsimp only
  rw [← mul_div_assoc, ← mul_assoc, mul_div_right_comm]
  exact whole.mul_mem hc (whole_nat _)

/-- The common multiplier clears the full alternating sum, without requiring
any p-adic congruence or nonvanishing hypothesis. -/
theorem clear_short {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (h e : ℕ) :
    (clearing A n h e : ℚ) * short A n h e ∈ whole := by
  rw [short, mul_sum]
  refine whole.sum_mem fun i hi => ?_
  rw [mul_left_comm, column, mul_sum]
  refine whole.mul_mem (whole.pow_mem (whole.neg_mem whole.one_mem) _) ?_
  exact whole.sum_mem fun t ht => clear_piece hA hn (mem_range.mp hi)
    (Nat.le_of_lt_succ (mem_range.mp ht)) e

/-- The manuscript's product U, starting at Aj and ending before Aj+t. -/
def shiftProduct (A j t : ℕ) : ℚ :=
  ∏ i ∈ range t, (((A*j+i : ℕ) : ℚ) / ((j+A*j+i+1 : ℕ) : ℚ))^4

/-- The exact one-step cancellation of the moving pole in the denominator. -/
theorem base_shift (j y : ℕ) :
    base j (y+1) * y^4 = base j y * (j+y+1)^4 := by
  have h := Nat.choose_mul_succ_eq (j+y) j
  rw [show j+y+1-j = y+1 by omega] at h
  rw [base, base, ← add_assoc j y 1, mul_comm (y+1), ← h]
  ring

/-- The shift product times the later denominator equals the initial one. -/
theorem shiftProduct_base (A j t : ℕ) :
    shiftProduct A j t * (base j (A*j+t) : ℚ) = base j (A*j) := by
  induction t with
  | zero => simp [shiftProduct]
  | succ t ih =>
    have hx : ((j+A*j+t+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hs := congrArg (Nat.cast : ℕ → ℚ) (base_shift j (A*j+t))
    rw [← add_assoc j (A*j) t, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at hs
    rw [shiftProduct, prod_range_succ, ← add_assoc (A*j) t 1, div_pow, ← ih, shiftProduct,
      mul_assoc, mul_comm _ (base j (A*j+t+1) : ℚ), ← mul_div_assoc, hs,
      mul_div_cancel_right₀ _ (pow_ne_zero 4 hx)]

/-- The expression for a summand using the explicit product of shifted
linear factors, before absorbing that product into the denominator. -/
theorem piece_product {A j : ℕ} (hA : 0 < A) (hj : 0 < j) (n e t : ℕ) :
    piece A n e j t =
      ((base n (A*n) : ℚ) / base j (A*j)) *
      ((coefficient A t j (A*j+e+t) : ℚ) / ((4*j+2 : ℕ) : ℚ)) *
      shiftProduct A j (e+t) := by
  have h0 := base_pos j (mul_pos hA hj)
  have h1 := base_pos j (show 0 < A*j+e+t by positivity)
  have h2 := shiftProduct_base A j (e+t)
  rw [← add_assoc (A*j)] at h2
  unfold piece
  dsimp only
  rw [Nat.cast_mul]
  have h3 : ((4*j+2 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  exact (by rw [← h2]; ring)

end OddZeta.SingleRow

#lint+ docBlameThm

