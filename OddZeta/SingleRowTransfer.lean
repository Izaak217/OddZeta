module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSteps
import Mathlib.Tactic.LinearCombination

/-! # OddZeta.SingleRowTransfer · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- The integer factor converting a native step into the initial scale. -/
def transfer (A n h e i t : ℕ) : ℚ :=
  ((clearing A n h e * base n (A*n) : ℕ) : ℚ) /
    ((base (n+i) (A*(n+i)+e+t) * (4*(n+i)+2) : ℕ) : ℚ)

/-- This conversion uses no inversions in the residue field. -/
theorem transfer_whole {A n h i t : ℕ} (hA : 0 < A) (hn : 0 < n)
    (hi : i < h) (ht : t ≤ A) (e : ℕ) : transfer A n h e i t ∈ whole := by
  have hy : 0 < A*(n+i)+e+t := by positivity
  exact quotient_whole (Nat.mul_ne_zero (base_pos (n+i) hy).ne' (by omega))
    (shifted_dvd hA hi ht e)

/-- Rational integers always admit a reduction, including zero. -/
theorem whole_agree {p : ℕ} [Fact p.Prime] {z : ℚ} (hz : z ∈ whole) : Agree p z z := by
  obtain ⟨a,rfl⟩ := hz
  exact Agree.int a

/-- All summands are compared on a common signed rational scale. -/
theorem read_transfer {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (p k h e i t : ℕ) (x : ℚ) :
    (clearing A n h e : ℚ) * readScale p k n (A*n) * x =
      (-1:ℚ)^i * transfer A n h e i t *
        (readScale p k (n+i) (A*(n+i)+e+t) * (((4*(n+i)+2 : ℕ) : ℚ) * x)) := by
  have hy : 0 < A*(n+i)+e+t := by positivity
  have hb := base_pos (n+i) hy
  have hf : ((4*(n+i)+2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hs : (-1:ℚ)^i * (-1:ℚ)^(n+i) = (-1:ℚ)^n := by
    rw [pow_add, mul_left_comm, ← mul_pow]
    simp
  rw [transfer, Nat.cast_mul, Nat.cast_mul, readScale, readScale, signedBase, signedBase]
  field_simp
  linear_combination -((clearing A n h e : ℚ) * base n (A*n) * (p:ℚ)^k * scale k * x) * hs

/-- The very same conversion applied to the right side yields a term in
the cleared short sum. -/
theorem piece_transfer (A n h e i t : ℕ) (s : ℚ) :
    (-1:ℚ)^i * transfer A n h e i t *
      ((coefficient A t (n+i) (A*(n+i)+e+t) : ℚ) * s) =
    (clearing A n h e : ℚ) * s * ((-1:ℚ)^i * piece A n e (n+i) t) := by
  rw [transfer, Nat.cast_mul, piece]
  ring

/-- All native pole intervals meet the same coarse window. -/
def SharedCut (p A n h e ℓ b : ℕ) : Prop :=
  ∀ i < h, ∀ t ≤ A, Cut p (A*(n+i)+e+t) (n+i+1) ℓ b

/-- The cleared two-row identity on the actual finite coefficients of R.
The right hand side is the same short rational for every admissible prime. -/
theorem short_congruence {p A n h e ℓ b : ℕ} [Fact p.Prime]
    (hA : 0 < A) (hn : 0 < n) (hc : SharedCut p A n h e ℓ b) (hs : ℓ+b < p) (k : ℕ) :
    Agree p ((clearing A n h e : ℚ) * readScale p k n (A*n) *
      (row k A e (n+h) - row k A e n))
      ((clearing A n h e : ℚ) * seed k ℓ b * short A n h e) := by
  have htel : row k A e (n+h) - row k A e n =
      ∑ i ∈ range h, ∑ t ∈ range (A+1), delta k A e (n+i) t := by
    simp only [sum_delta]
    simpa only [Nat.add_zero, ← add_assoc] using
      (sum_range_sub (fun i => row k A e (n+i)) h).symm
  rw [htel, short, mul_sum, mul_sum]
  refine Agree.sum fun i hi => ?_
  rw [column, mul_sum, mul_sum, mul_sum]
  refine Agree.sum fun t ht => ?_
  have hit := mem_range.mp hi
  have htt := Nat.le_of_lt_succ (mem_range.mp ht)
  have hx := native_delta (k := k) (by positivity) (hc i hit t htt) hs
  have hu := (Good.minusOne (p := p)).pow i
  have hv := whole_agree (p := p) (transfer_whole hA hn hit htt e)
  rw [read_transfer hA hn p k h e i t, ← piece_transfer]
  exact (hu.refl.mul hv).mul hx

/-- The endpoint has one less linear denominator than an order summand.
This is why no assumption on the carry indicator of the later row is needed. -/
theorem endpoint_dvd {A : ℕ} (hA : 0 < A) (n h e : ℕ) :
    base (n+h) (A*(n+h)) ∣ clearing A n h e * base n (A*n) := by
  let M := span A h e
  let L := frame A n M
  have h1 : h ≤ A*h := Nat.le_mul_of_pos_left _ hA
  have hM : h+A*h ≤ M := by unfold M span; rw [Nat.add_mul, one_mul]; omega
  have hc : (n+h+(n+h)).choose (n+h) ∣ L * (n+n).choose n := by
    rw [show n+h+(n+h) = n+n+(h+h) by omega]
    exact frame_choose (Or.inr (Or.inl (by omega))) (by omega)
  have hb : (n+h+A*(n+h)).choose (n+h) ∣ L * (n+A*n).choose n := by
    rw [show n+h+A*(n+h) = n+A*n+(h+A*h) by ring]
    exact frame_choose (Or.inr (Or.inr (Or.inr rfl))) hM
  have hy : A*(n+h) ∣ L := by
    rw [Nat.mul_add]
    exact crossing_dvd (x := A*n) (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) dvd_rfl
  have hd := Nat.mul_dvd_mul hc (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul hy hb) 4)
  refine (hd.trans (dvd_mul_right _ (2 * L * (A*n)^4))).trans ?_
  exact dvd_of_eq (by unfold clearing base L M; ring)

end OddZeta.SingleRow

#lint+ docBlameThm

