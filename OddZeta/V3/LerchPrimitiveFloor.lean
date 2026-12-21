module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveNormalized
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform lower estimates for the ordinary cyclotomic product · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m : ℕ} {r : ℝ} {q : Nat.Primes}

/-- Lower bound for a finite residual product by a full geometric
tail. No logarithms or infinite-product approximation is required. -/
theorem geometric_floor (hr : 0 ≤ r) (hr' : r < 1) (k n : ℕ) :
    1 - r ^ k / (1 - r) ≤ ∏ i ∈ range n, (1 - r ^ (k + i)) := by
  have hp : 0 < 1 - r := by linarith
  induction n generalizing k with
  | zero =>
    rw [prod_range_zero]
    exact sub_le_self _ (by positivity)
  | succ n ih =>
    rw [prod_range_succ', Nat.add_zero]
    have hx (i : ℕ) : k + (i + 1) = k + 1 + i := by omega
    conv_rhs => enter [1,2,i]; rw [hx i]
    have hle : 0 ≤ 1 - r ^ k := sub_nonneg.mpr (pow_le_one₀ hr hr'.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (k + 1)) hle)
    rw [pow_succ]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (r ^ k)) hr]

/-- Take the first two factors exactly and apply the geometric floor
only from the third index onward. -/
theorem finite_floor (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    (1 - r ^ 3 / (1 - r)) * (1 - r ^ 2) * (1 - r) ≤
      ∏ d ∈ m.divisors, (1 - r ^ d) := by
  have hd : m.divisors ⊆ Ico 1 (m + 3) := by
    intro d h
    exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors h, by have := Nat.divisor_le h; omega⟩
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ hd
    (fun d _ => sub_nonneg.mpr (pow_le_one₀ hr hr'.le))
    (fun d _ _ => sub_le_self _ (pow_nonneg hr d)))
  rw [prod_Ico_eq_prod_range, show m + 3 - 1 = m + 2 by omega,
    prod_range_succ', prod_range_succ']
  have he (i : ℕ) : 1 + (i + 1 + 1) = 3 + i := by omega
  simp only [he, Nat.zero_add, Nat.add_zero, pow_one, one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (geometric_floor hr hr' 3 m)
      (sub_nonneg.mpr (pow_le_one₀ hr hr'.le))) (sub_nonneg.mpr hr'.le)

/-- A rational choice of ratio gives a uniform cyclotomic lower bound. -/
theorem cyclo_floor (q : Nat.Primes) (hm : 0 < m)
    (hr : (q.val : ℝ)⁻¹ ≤ r) (hr' : r < 1) :
    (1 - r ^ 3 / (1 - r)) * (1 - r ^ 2) * (1 - r) * (q.val : ℝ) ^ m.totient ≤
      cyclo q m := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hr₀ := le_trans (by positivity : 0 ≤ (q.val : ℝ)⁻¹) hr
  apply (le_div_iff₀ (by positivity : 0 < (q.val : ℝ) ^ m.totient)).mp
  refine (finite_floor hr₀ hr' m).trans (le_trans ?_ (normalized_floor q hm))
  exact prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hr₀ hr'.le))
    (fun d _ => sub_le_sub_left (pow_le_pow_left₀ (by positivity) hr d) _)

/-- The quarter bound valid at every rational prime. -/
theorem cyclo_four (q : Nat.Primes) (hm : 0 < m) :
    q.val ^ m.totient < 4 * cyclo q m := by
  have hq : (2 : ℝ) ≤ q.val := by exact_mod_cast q.property.two_le
  have hr : (q.val : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    gcongr
  have hp := cyclo_floor q hm hr (by norm_num)
  have hx : (0 : ℝ) < q.val ^ m.totient := by positivity
  exact_mod_cast (show (q.val : ℝ) ^ m.totient < 4 * (cyclo q m : ℝ) by linarith)

/-- The strengthened factor three quarters used for split sign orbits. -/
theorem cyclo_three (hq : 5 ≤ q.val) (hm : 0 < m) :
    3 * q.val ^ m.totient < 4 * cyclo q m := by
  have hq' : (5 : ℝ) ≤ q.val := by exact_mod_cast hq
  have hr : (q.val : ℝ)⁻¹ ≤ 1 / 5 := by
    rw [← one_div]
    gcongr
  have hp := cyclo_floor q hm hr (by norm_num)
  have hx : (0 : ℝ) < q.val ^ m.totient := by positivity
  exact_mod_cast (show 3 * (q.val : ℝ) ^ m.totient < 4 * (cyclo q m : ℝ) by linarith)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
