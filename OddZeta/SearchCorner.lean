module

import Batteries.Tactic.Lint
public import OddZeta.SearchStep
public import OddZeta.SearchRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCorner · v0.3.1

Prime-square inputs at the lower corner. The sole retained pole gives explicit nonzero third and fourth coefficients.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- The unique possible carry of the central binomial. -/
def carry (n p : ℕ) : ℕ := if p ≤ 2*n then 1 else 0

/-- Value used as the unit in the corner expansion. -/
def leading (n u p : ℕ) : ℚ :=
  ((p:ℚ)^carry n p / Z n) * ((p:ℚ) * Den.factor n u)^4

/-- Coefficient of the rescaled normalized kernel, evaluated at the corner. -/
def kernelInput (n u p i : ℕ) : ℚ :=
  (p:ℚ)^(4+carry n p+i) * (state 4 u n).1 i

/-- Scaled seventh-order corner row. -/
def rowInput (n u p : ℕ) : ℚ :=
  60 * (p:ℚ)^(8+carry n p) * row 4 n u

/-- The rational calculation uses the actual normalized kernel coefficients. -/
theorem kernelInput_eq (n u p : ℕ) {i : ℕ} (hi : i ≤ 4) :
    kernelInput n u p i = (p:ℚ)^(4+carry n p+i) * coeff i (kernel n u) := by
  rw [kernelInput, (state_spec 4 u n).1 i hi]

/-- Pull out the normalized unit and leave the rescaled formal band. -/
theorem kernelInput_band (n p : ℕ) {u i : ℕ} (hu : 0 < u) (hi : i ≤ 4) :
    kernelInput n u p i = leading n u p * coeff i (band p u (n+1)) := by
  have hs := congrArg (coeff i) (F_rescale p n hu)
  rw [coeff_rescale, coeff_C_mul] at hs
  rw [kernelInput_eq _ _ _ hi, kernel, coeff_C_mul, leading, pow_add, pow_add, div_eq_mul_inv]
  linear_combination (p:ℚ)^4 * (p:ℚ)^carry n p * (Z n)⁻¹ * hs

/-- The fourfold geometric series left by one pole. -/
theorem sole_pole (i : ℕ) : coeff i (band 1 1 1) = ((3+i).choose 3:ℚ) := by
  have h : geom (1:ℚ) = pole 1 := by
    ext k
    simp [geom, pole_coeff]
  rw [band, prod_range_one, Nat.add_zero, Nat.cast_one, div_one, h,
    show 4 = 3+1 by rfl, pole_pow]
  simp

variable {p : ℕ} [hp : Fact p.Prime]

/-- If both indices are below p, their sum and both doubles are below p squared. -/
theorem small_sum {n u : ℕ} (hn : n < p) (hu : u < p) : u+n < p*p := by
  nlinarith only [hn, hu, hp.out.two_le]

/-- The p factor exactly cancels the single carried binomial in the pole interval. -/
theorem factor_unit {n u : ℕ} (hn : n < p) (hu : u < p) (hu' : 0 < u)
    (hs : p < u+n) : Good p ((p:ℚ) * Den.factor n u) := by
  have hq := good_quotient (Nat.choose_pos (by omega : n ≤ u+n)).ne'
    ((binom_value (small_sum hn hu)).trans
      (ite_eq_left (by rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hu]; omega)))
  have hv := ((Good.small hu' hu).mul hq).inv
  rw [Den.factor]
  convert hv using 1
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The carry indicator also cancels the exact order of the normalization. -/
theorem normalization_unit {n : ℕ} (hl : 2 < p) (hn : n < p) :
    Good p ((p:ℚ)^carry n p / Z n) := by
  have hh : 2*n < p*p := by rw [two_mul]; exact small_sum hn hn
  rw [carry]
  split
  next h =>
    rw [pow_one, ← inv_div]
    exact (Z_quotient hl hh (by rw [Nat.mod_eq_of_lt hn]; exact h)).inv
  next h =>
    rw [pow_zero, one_div]
    exact (Z_unit hl hh (by rw [Nat.mod_eq_of_lt hn]; omega)).inv

/-- The leading constant is an actual unit at each prime used by the box. -/
theorem leading_unit {n u : ℕ} (hl : 2 < p) (hn : n < p) (hu : u < p) (hu' : 0 < u)
    (hs : p < u+n) : Good p (leading n u p) :=
  (normalization_unit hl hn).mul ((factor_unit hn hu hu' hs).pow 4)

/-- Exact prime reduction of any coefficient through degree four. -/
theorem input_reduction {n u : ℕ} (hl : 2 < p) (hn : n < p) (hu : u < p)
    (hu' : 0 < u) (hs : p < u+n) {i : ℕ} (hi : i ≤ 4) :
    Agree p (kernelInput n u p i) (leading n u p * ((3+i).choose 3:ℚ)) := by
  have hc : Cut p u (n+1) 0 1 := by
    constructor <;> norm_num [mul_two] <;> omega
  have hd := band_reduction hc (by omega) i
  rw [sole_pole] at hd
  rw [kernelInput_band _ _ hu' hi]
  exact (leading_unit hl hn hu hu' hs).refl.mul hd

/-- Both needed binomial coefficients are units, even when p is below 35. -/
theorem low_binomial_unit (hl : 7 < p) {i : ℕ} (hi : i = 3 ∨ i = 4) :
    Good p ((3+i).choose 3) := by
  have h5 := Good.small (by decide : 0 < 5) (by omega : 5 < p)
  rcases hi with rfl | rfl
  · rw [show (3+3:ℕ).choose 3 = 4*5 by decide, Nat.cast_mul]
    exact (Good.small (by decide : 0 < 4) (by omega : 4 < p)).mul h5
  · rw [show (3+4:ℕ).choose 3 = 7*5 by decide, Nat.cast_mul]
    exact (Good.small (by decide : 0 < 7) hl).mul h5

/-- Third and fourth corner inputs are units at every chosen prime above seven. -/
theorem input_unit {n u : ℕ} (hl : 7 < p) (hn : n < p) (hu : u < p)
    (hu' : 0 < u) (hs : p < u+n) {i : ℕ} (hi : i = 3 ∨ i = 4) :
    Good p (kernelInput n u p i) :=
  (input_reduction (by omega : 2 < p) hn hu hu' hs (by omega : i ≤ 4)).good
    ((leading_unit (by omega) hn hu hu' hs).mul (low_binomial_unit hl hi))

end OddZeta.Search

#lint+ docBlameThm
