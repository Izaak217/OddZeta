module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientFilter
public import OddZeta.V3.QuotientAngles
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTaps · v3.0.0

The true forward filter tends coefficientwise to the identity as h grows.
No bound on the origin is used here.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

/-- Coefficientwise convergence of rational polynomials toward the identity. -/
def Taps (P : ℕ → ℚ[X]) : Prop :=
  ∀ i, Tendsto (fun h => ((P h).coeff i : ℝ)) atTop (𝓝 ((1 : ℚ[X]).coeff i : ℝ))

/-- Products of filters converging to the identity have the same property. -/
theorem Taps.mul {P Q : ℕ → ℚ[X]} (hp : Taps P) (hq : Taps Q) :
    Taps fun h => P h * Q h := by
  intro i
  have he : (1 : ℚ[X]).coeff i = ((1 : ℚ[X]) * 1).coeff i := by rw [mul_one]
  rw [he]
  simp only [coeff_mul, Rat.cast_sum, Rat.cast_mul]
  apply tendsto_finsetSum
  exact fun j _ => (hp _).mul (hq _)

/-- Positive or zero integral multiplicities are allowed. -/
theorem Taps.pow {P : ℕ → ℚ[X]} (hp : Taps P) (d : ℕ) : Taps fun h => P h ^ d := by
  induction d with
  | zero => simp only [pow_zero]; exact fun _ => tendsto_const_nhds
  | succ d ih => simp only [pow_succ]; exact ih.mul hp

/-- A strict interior point has decaying real powers. -/
theorem point_decay {q : ℚ} (hx : ‖(q : ℂ)‖ < 1) :
    Tendsto (fun h : ℕ => ((q ^ h : ℚ) : ℝ)) atTop (𝓝 0) := by
  simp only [Rat.cast_pow]
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rwa [Real.norm_eq_abs, ← Complex.norm_ratCast]

/-- A single forward orbit filter tends to the identity. -/
theorem taps_one {q : ℚ} (hx : ‖(q : ℂ)‖ < 1) (r : ℕ) :
    Taps fun h => 1 - C (q ^ h) * X ^ r := by
  intro i
  simp only [coeff_sub, coeff_C_mul, Rat.cast_sub, Rat.cast_mul]
  simpa only [zero_mul, sub_zero] using
    ((point_decay hx).mul_const (((X ^ r : ℚ[X]).coeff i : ℚ) : ℝ)).const_sub
      (((1 : ℚ[X]).coeff i : ℚ) : ℝ)

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}

/-- The full filter has the same coefficientwise limit. -/
theorem taps_grid (hx : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (r d : ι → ℕ) :
    Taps fun h => (gridWeights S r d x h).reverse := by
  simp_rw [grid_forward]
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fun _ => tendsto_const_nhds
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact ((taps_one (hx i (mem_insert_self _ _)) (r i)).pow (d i)).mul
      (ih fun j hj => hx j (mem_insert_of_mem hj))

/-- The constant frequency survives with limiting scale one. -/
theorem constant_tap (hx : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (r d : ι → ℕ) :
    Tendsto (fun h => (((gridWeights S r d x h).eval 1 : ℚ) : ℝ)) atTop (𝓝 1) := by
  simp only [gridWeights, grid, eval_prod, eval_pow, eval_sub, eval_X, eval_C,
    one_pow, Rat.cast_prod, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
  have ht (i : ι) (hi : i ∈ S) :=
    (((point_decay (hx i hi)).const_sub 1).pow (d i))
  simpa only [Rat.cast_pow, sub_zero, one_pow, prod_const_one] using
    tendsto_finsetProd S ht


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
