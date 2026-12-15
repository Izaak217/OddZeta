module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectBits
public import OddZeta.Expansion
public import OddZeta.SingleRowSeedMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectCenter · v0.3.1

A common denominator and a linear bit bound for every finite rational logarithm sum.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

open Asym

/-- Elementary dyadic form of the linear Chebyshev bound. -/
theorem lcm_bits (n : ℕ) : n.lcmUpto ≤ 2^(14*n) := by
  have h₁ : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at this
    linarith
  have h₂ : (0:ℝ) < n.lcmUpto := Nat.cast_pos.mpr (Nat.lcmUpto_pos _)
  have hl : (n.lcmUpto:ℝ) ≤ 2^(14*n) := by
    apply (Real.log_le_log_iff h₂ (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    nlinarith only [SingleRow.lcm_cost n,mul_le_mul_of_nonneg_right h₁
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact_mod_cast hl

/-- Denominator of an exact reciprocal of a natural number. -/
theorem unit_den (n : ℕ) : (1/(n:ℚ)).den ∣ n := by
  have hd := Rat.den_dvd 1 (n:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_one] at hd
  exact Int.natCast_dvd_natCast.mp hd

/-- A common denominator clears any finite sum of fractions separately cleared by it. -/
theorem sum_den {ι : Type} (L : Finset ι) (f : ι → ℚ) (D : ℕ)
    (h : ∀ i ∈ L, (f i).den ∣ D) : (∑ i ∈ L, f i).den ∣ D := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    rw [sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

/-- The logarithm sum needs one power of three and one lcm,
regardless of how many rational additions occurred. -/
theorem center_den (n : ℕ) : (rationalCenter n).den ∣ 3^(2*n)*(2*n).lcmUpto := by
  unfold rationalCenter
  apply (Rat.mul_den_dvd _ _).trans
  rw [show (8:ℚ).den = 1 by decide,one_mul]
  apply sum_den
  intro i hi
  have hu := mem_range.mp hi
  have he : (1/3:ℚ)^(2*i+1)/(2*(i:ℚ)+1) =
      1/((3^(2*i+1)*(2*i+1):ℕ):ℚ) := by
    push_cast
    rw [div_pow,one_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  apply (unit_den _).trans
  have hd : 2*i+1 ∣ (2*n).lcmUpto := by
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr (show 1 ≤ 2*i+1 ∧ 2*i+1 ≤ 2*n by omega))
  exact Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega)) hd

/-- Magnitude and denominator of every intermediate center sum are
bounded by powers of two with exponents linear in its truncation index. -/
theorem center_bits (n : ℕ) : Short (32*n+3) (rationalCenter n) := by
  constructor
  · have he : |rationalCenter n| ≤ 8*(n:ℚ) := by
      rw [rationalCenter,abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 8)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ range n, (1:ℚ) := by
          apply sum_le_sum
          intro i _
          rw [abs_of_nonneg (by positivity)]
          exact (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg i : (0:ℚ) ≤ i)])).trans
            (pow_le_one₀ (by norm_num) (by norm_num))
        _ = (n:ℚ) := by simp
    refine he.trans ?_
    have hn : (n:ℚ) ≤ 2^(32*n) := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 32*n))
    rw [pow_add]
    linarith
  · apply (Nat.le_of_dvd (Nat.mul_pos (by positivity) (Nat.lcmUpto_pos _)) (center_den n)).trans
    have h : 3^(2*n) ≤ 2^(2*(2*n)) := by
      rw [pow_mul (2:ℕ) 2 (2*n)]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (2*n)
    refine (Nat.mul_le_mul h (lcm_bits (2*n))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
