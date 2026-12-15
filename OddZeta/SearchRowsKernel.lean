module

import Batteries.Tactic.Lint
public import OddZeta.GridPhase
public import OddZeta.RowInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRowsKernel · v0.3.1

The mass and the slope in the two-row inverse on the original fourfold kernel.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel PowerSeries

/-- The two-row slope as a rational function at positive integral arguments. -/
def slope (n u : ℕ) : ℚ :=
  4 * (∑ i ∈ range (n+1), 1 / ((u+i:ℕ):ℚ)) - 2 / (2 * (u:ℚ) + n)

/-- The positive normalized mass before passing to real series. -/
noncomputable def weight (n u : ℕ) : ℚ := coeff 0 (G n u) / |Z n|

/-- Constant term of the centered kernel. -/
theorem centered_zero (n u : ℕ) :
    coeff 0 (G n u) = (2*(u:ℚ)+n) * coeff 0 (F n u) := by
  rw [G, coeff_zero_eq_constantCoeff, D]
  simp [map_ofNat]

/-- The first derivative of the uncentered kernel at zero. -/
theorem first_F (n : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff 1 (F n u) = 4 * (∑ i ∈ range (n+1), 1 / ((u+i:ℕ):ℚ)) * coeff 0 (F n u) := by
  have he := congrArg (coeff 0) (F_deriv n hu)
  rw [coeff_derivative, coeff_zero_eq_constantCoeff, map_mul, map_mul, map_ofNat,
    map_sum] at he
  simp only [← coeff_zero_eq_constantCoeff, pole_coeff, pow_one,
    Nat.cast_zero, zero_add, mul_one] at he
  exact he

/-- In the first two coordinates the coefficient ratio is the explicit slope. -/
theorem centered_one (n : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff 1 (G n u) = coeff 0 (G n u) * slope n u := by
  rw [centered_zero, slope, G, add_mul, mul_assoc, map_add, coeff_natCast_mul,
    show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat _ _).symm, coeff_C_mul, D, sub_mul,
    map_sub, coeff_C_mul, show 1 = 0 + 1 by rfl, coeff_succ_X_mul, Nat.zero_add,
    first_F n hu]
  have hp : 2*(u:ℚ)+n ≠ 0 := by positivity
  field_simp
  ring

/-- Exact expression for a normalized order increment at the constant term. -/
theorem F_ratio_zero (n u : ℕ) :
    coeff 0 (F (n+1) u) =
      (((n+1:ℕ):ℚ) / ((u+(n+1):ℕ):ℚ))^4 * coeff 0 (F n u) := by
  rw [F_succ, coeff_zero_eq_constantCoeff, map_mul,
    map_mul, map_pow, map_pow, map_natCast, ← coeff_zero_eq_constantCoeff,
    pole_coeff, pow_one, ← mul_pow, mul_one_div]

/-- Positivity of the uncentered constant term. -/
theorem F_zero_pos (n : ℕ) {u : ℕ} (hu : 0 < u) : 0 < coeff 0 (F n u) := by
  rw [F]
  exact coeff_pos_mul (pole_pow_pos hu 3) (tail_nonneg n u).1 (tail_nonneg n u).2 0

/-- The uncentered constant term decreases at each step of the order. -/
theorem F_zero_decreases (n : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff 0 (F (n+1) u) < coeff 0 (F n u) := by
  rw [F_ratio_zero]
  apply mul_lt_of_lt_one_left (F_zero_pos n hu)
  apply pow_lt_one₀ (by positivity) _ (by decide)
  rw [div_lt_one (by positivity)]
  exact_mod_cast (by omega : n+1 < u+(n+1))

/-- The absolute endpoint factor grows by at least a factor of two. -/
theorem Z_doubles (n : ℕ) : 2 * |Z n| ≤ |Z (n+1)| := by
  have he := congrArg abs (Z_rec n)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ((n+1:ℕ):ℚ)),
    abs_of_pos (by push_cast; linarith [(Nat.cast_nonneg (α := ℚ) n)] :
      0 < 4*((n+1:ℕ):ℚ)-2)] at he
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n+1:ℕ):ℚ))).mp
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) n])
    (abs_nonneg _)

/-- Positive mass at every positive abscissa. -/
theorem weight_pos (n : ℕ) {u : ℕ} (hu : 0 < u) : 0 < weight n u := by
  rw [weight, centered_zero]
  exact div_pos (mul_pos (by positivity) (F_zero_pos n hu)) (abs_pos.mpr (Z_ne n))

/-- Strict decrease of mass in the convolution order. -/
theorem weight_order {u : ℕ} (hu : 0 < u) : StrictAnti (fun n => weight n u) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have h : coeff 0 (G (n+1) u) < 2 * coeff 0 (G n u) := by
    rw [centered_zero, centered_zero, ← mul_assoc]
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_left (F_zero_decreases n hu) (by positivity)) ?_
    apply mul_le_mul_of_nonneg_right _ (F_zero_pos n hu).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) n,
      show (1:ℚ) ≤ u by exact_mod_cast (show 1 ≤ u by omega)]
  rw [weight, weight, div_lt_div_iff₀ (abs_pos.mpr (Z_ne _)) (abs_pos.mpr (Z_ne _))]
  refine (mul_lt_mul_of_pos_right h (abs_pos.mpr (Z_ne n))).trans_le ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Z_doubles n)
    (by rw [centered_zero]; exact (mul_pos (by positivity) (F_zero_pos n hu)).le)

end OddZeta.Search

#lint+ docBlameThm
