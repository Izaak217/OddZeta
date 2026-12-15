module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowShort

/-! # OddZeta.SingleRowMonotone · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Increasing either argument increases the two-part binomial coefficient. -/
theorem choose_pair_mono {j y k z : ℕ} (hj : j ≤ k) (hy : y ≤ z) :
    (j+y).choose j ≤ (k+z).choose k := by
  rw [Nat.choose_symm_add]
  refine (Nat.choose_le_choose y (show j+y ≤ k+y by omega)).trans ?_
  rw [← Nat.choose_symm_add (a := k)]
  exact Nat.choose_le_choose _ (by omega)

/-- The central binomial multiplier increases by a factor at least three. -/
theorem central_step {j : ℕ} (hj : 1 ≤ j) :
    3 * (j+j).choose j ≤ (j+1+(j+1)).choose (j+1) := by
  rw [← two_mul, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
    ← Nat.centralBinom_eq_two_mul_choose]
  apply le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
  rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The remaining factors are monotone when the start increases. -/
theorem base_step {j y z : ℕ} (hj : 1 ≤ j) (hy : y ≤ z) :
    3 * base j y ≤ base (j+1) z := by
  rw [base, base, ← mul_assoc]
  exact Nat.mul_le_mul (central_step hj)
    (Nat.pow_le_pow_left (Nat.mul_le_mul hy (choose_pair_mono (by omega) hy)) _)

/-- The step coefficients are strictly positive at positive orders. -/
theorem coefficient_pos (A t y : ℕ) {j : ℕ} (hj : 0 < j) : 0 < coefficient A t j y := by
  rw [coefficient]
  split <;> positivity

/-- Both the linear and the quadratic numerators grow by at most 9/4
on an order step. The assumption j ≥ 2 is uniform in the delay. -/
theorem coefficient_step {A j : ℕ} (hA : 0 < A) (hj : 2 ≤ j) (e t : ℕ) :
    4 * coefficient A t (j+1) (A*(j+1)+e+t) ≤ 9 * coefficient A t j (A*j+e+t) := by
  let y := A*j+e+t
  let z := A*(j+1)+e+t
  have hy : 2*A ≤ A*j := by rw [mul_comm 2 A]; exact Nat.mul_le_mul_left A hj
  have hz : z = y + A := by unfold z y; ring
  have hmul {u v x w : ℕ} (h1 : 2*u ≤ 3*x) (h2 : 2*v ≤ 3*w) :
      4 * (u*v) ≤ 9 * (x*w) := by
    convert Nat.mul_le_mul h1 h2 using 1 <;> ring
  change 4 * coefficient A t (j+1) z ≤ 9 * coefficient A t j y
  rw [coefficient, coefficient]
  by_cases ht : t = A
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hx : 2*(z-1) ≤ 3*(y-1) := by unfold z y; rw [Nat.mul_add]; omega
    have hk : 2*(j+1+1) ≤ 3*(j+1) := by omega
    nlinarith only [hmul hx hx, hmul hk hx, hmul hk hk]
  · rw [ite_eq_right ht, ite_eq_right ht]
    apply hmul
    · omega
    · have h : 2*A ≤ y := by unfold y; omega
      omega

/-- Every individual piece is positive. -/
theorem piece_pos {A n j : ℕ} (hA : 0 < A) (hn : 0 < n) (hj : 0 < j) (e t : ℕ) :
    0 < piece A n e j t := by
  have h0 := base_pos n (mul_pos hA hn)
  have h1 := base_pos j (show 0 < A*j+e+t by positivity)
  have h2 := coefficient_pos A t (A*j+e+t) hj
  unfold piece
  dsimp only
  positivity

/-- Strict descent term by term. This establishes the sign without an
asymptotic expansion in the delay parameter. -/
theorem piece_lt {A n j : ℕ} (hA : 0 < A) (hn : 0 < n) (hj : 2 ≤ j) (e t : ℕ) :
    piece A n e (j+1) t < piece A n e j t := by
  let y := A*j+e+t
  let z := A*(j+1)+e+t
  have hy : 0 < y := by unfold y; positivity
  have hz : y ≤ z := by unfold z y; rw [Nat.mul_add]; omega
  have h0 := base_pos n (mul_pos hA hn)
  have h1 := base_pos j hy
  have h2 := base_pos (j+1) (hy.trans_le hz)
  have hc : coefficient A t (j+1) z < 3 * coefficient A t j y := by
    have h := coefficient_step hA hj e t
    have h' := coefficient_pos A t y (show 0 < j by omega)
    change 4 * coefficient A t (j+1) z ≤ 9 * coefficient A t j y at h
    omega
  have hd : 3 * (base j y * (4*j+2)) ≤ base (j+1) z * (4*(j+1)+2) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (base_step (by omega) hz) (by omega)
  have hcross :
      base n (A*n) * coefficient A t (j+1) z * (base j y * (4*j+2)) <
        base n (A*n) * coefficient A t j y * (base (j+1) z * (4*(j+1)+2)) := by
    calc
      _ < base n (A*n) * (3 * coefficient A t j y) * (base j y * (4*j+2)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hc h0) (by positivity)
      _ = base n (A*n) * coefficient A t j y * (3 * (base j y * (4*j+2))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  unfold piece
  dsimp only
  have hy' : 0 < ((base j y * (4*j+2) : ℕ) : ℚ) := by positivity
  have hz' : 0 < ((base (j+1) z * (4*(j+1)+2) : ℕ) : ℚ) := by positivity
  rw [div_lt_div_iff₀ hz' hy']
  exact_mod_cast hcross

end OddZeta.SingleRow

#lint+ docBlameThm

