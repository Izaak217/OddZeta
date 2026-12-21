module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionCurves
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! # Polynomial interpolation of unipotent powers · v3.0.0

The old action is written as 1 plus a nilpotent endomorphism. Its
integer powers are interpolated by a finite binomial polynomial.
Only the first term survives in each associated graded quotient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset Polynomial
open Elliptic (ScalarCurve)

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- The binomial coefficient as a function of the first variable. -/
def bin (k : ℕ) (t : K) : K :=
  (descPochhammer K k).eval t / (Nat.factorial k : K)

/-- Binomial polynomials take the ordinary binomial values at natural numbers. -/
theorem bin_nat [CharZero K] (k n : ℕ) : bin k (n : K) = (n.choose k : K) :=
  (Nat.cast_choose_eq_descPochhammer_div K n k).symm

/-- The first binomial polynomial is the parameter. -/
theorem bin_one (t : K) : bin 1 t = t := by simp [bin]

/-- Each binomial polynomial is a scalar curve. -/
theorem bin_curve (k : ℕ) : ScalarCurve (bin (K := K) k) := by
  refine ⟨descPochhammer K k * C (Nat.factorial k : K)⁻¹,fun t => ?_⟩
  rw [eval_mul, eval_C, bin, div_eq_mul_inv]

/-- Increment of a unipotent element raised to a scalar parameter. -/
def rise (m : ℕ) (a : A) (t : K) : A :=
  ∑ k ∈ range (m+1), bin (k+1) t • a^(k+1)

/-- Polynomiality of the unipotent interpolation in the old algebra. -/
theorem rise_curve (m : ℕ) (a : A) : Curve K (fun t : K => rise m a t) := by
  unfold rise
  apply Curve.sum
  exact fun k _ => Curve.smul (bin_curve (k+1)) (Curve.const _)

/-- The first and higher terms of an interpolated power. -/
theorem rise_split (m : ℕ) (a : A) (t : K) :
    rise m a t = (∑ k ∈ range m, bin (k+2) t • a^(k+2)) + t • a := by
  rw [rise, Finset.sum_range_succ', bin_one, pow_one]

/-- The untruncated natural power expansion in increment coordinates. -/
theorem natural_expansion (a : A) (n : ℕ) :
    (1+a)^n - 1 = ∑ k ∈ range n, (n.choose (k+1)) • a^(k+1) := by
  rw [add_comm (1 : A), (Commute.one_right a).add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  apply sum_congr rfl
  intro k _
  rw [nsmul_eq_mul, Nat.cast_comm]

/-- At every integer, the interpolant is the increment of the actual power. -/
theorem rise_nat [CharZero K] {m : ℕ} {a : A} (ha : a^(m+1) = 0) (n : ℕ) :
    rise m a (n : K) = (1+a)^n - 1 := by
  simp only [rise, bin_nat, Nat.cast_smul_eq_nsmul, natural_expansion]
  rcases le_total (m+1) n with h|h
  · apply sum_subset (range_mono h)
    intro k _ hk
    have hmk : m+1 ≤ k+1 := by simp only [mem_range] at hk; omega
    rw [pow_eq_zero_of_le hmk ha, smul_zero]
  · symm
    apply sum_subset (range_mono h)
    intro k _ hk
    have hnk : n < k+1 := by simp only [mem_range] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hnk, zero_smul]

/-- Conjugation is linear and respects the interpolation of powers. -/
theorem rise_map (f : A →ₐ[K] A) (m : ℕ) (a : A) (t : K) :
    f (rise m a t) = rise m (f a) t := by
  simp only [rise, map_sum, map_smul, map_pow]

end OddZeta.V3.Beta

#lint+ docBlameThm
