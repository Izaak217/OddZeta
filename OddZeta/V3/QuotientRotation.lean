module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTilt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRotation · v3.0.0

Rotate the actual rational filter. Its aggregate angular components
cannot vanish simultaneously, by evaluation at a fourth root of unity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

/-- Real tap of the rotated forward filter. -/
def tapA (P : ℕ → ℚ[X]) (q : ℚ) (m h i : ℕ) : ℝ :=
  ((P h).coeff i : ℝ) * (axisA q (m+i*h) : ℝ)

/-- Imaginary tap of the rotated forward filter. -/
def tapB (P : ℕ → ℚ[X]) (q : ℚ) (m h i : ℕ) : ℝ :=
  ((P h).coeff i : ℝ) * (axisB q (m+i*h) : ℝ)

/-- First rational component before the axis is tilted. -/
def baseA (P : ℕ → ℚ[X]) (n h : ℕ) : ℚ :=
  ∑ i ∈ range n, (P h).coeff i * axisA 0 (i*h)

/-- Second rational component before the axis is tilted. -/
def baseB (P : ℕ → ℚ[X]) (n h : ℕ) : ℚ :=
  ∑ i ∈ range n, (P h).coeff i * axisB 0 (i*h)

/-- A bounded angular factor does not prevent decay of a shifted tap. -/
theorem bounded_decay {x y : ℕ → ℝ} {b : ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hy : ∀ i, ‖y i‖ ≤ b) : Tendsto (fun i => x i * y i) atTop (𝓝 0) := by
  have ht := hx.norm.mul_const b
  rw [norm_zero, zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)

variable {P : ℕ → ℚ[X]} {n : ℕ}

/-- Limit of each rotated real tap. -/
theorem Taps.left (hp : Taps P) (q : ℚ) (m i : ℕ) :
    Tendsto (fun h => tapA P q m h i) atTop
      (𝓝 (if i = 0 then (axisA q m : ℝ) else 0)) := by
  rcases eq_or_ne i 0 with rfl|hi
  · simpa [tapA] using (hp 0).mul_const (axisA q m : ℝ)
  rw [ite_eq_right hi]
  apply bounded_decay _ (fun h => (axes_bound q (m+i*h)).1)
  simpa [coeff_one, hi] using hp i

/-- Limit of each rotated imaginary tap. -/
theorem Taps.right (hp : Taps P) (q : ℚ) (m i : ℕ) :
    Tendsto (fun h => tapB P q m h i) atTop
      (𝓝 (if i = 0 then (axisB q m : ℝ) else 0)) := by
  rcases eq_or_ne i 0 with rfl|hi
  · simpa [tapB] using (hp 0).mul_const (axisB q m : ℝ)
  rw [ite_eq_right hi]
  apply bounded_decay _ (fun h => (axes_bound q (m+i*h)).2)
  simpa [coeff_one, hi] using hp i

/-- Real and imaginary parts of the filter value on the circle. -/
theorem components (h : ℕ) (hp : (P h).natDegree < n) :
    (baseA P n h : ℂ) + (baseB P n h : ℂ) * Complex.I =
      ((P h).map (Rat.castHom ℂ)).eval (Complex.I ^ h) := by
  have hd : ((P h).map (Rat.castHom ℂ)).natDegree < n :=
    natDegree_map_le.trans_lt hp
  rw [baseA, baseB, Rat.cast_sum, Rat.cast_sum, sum_mul, ← sum_add_distrib,
    eval_eq_sum_range' hd]
  apply sum_congr rfl
  intro i _
  rw [Rat.cast_mul, Rat.cast_mul, mul_assoc, ← mul_add, axis_complex,
    Rat.cast_zero, zero_mul, add_zero, one_mul, coeff_map, Rat.coe_castHom,
    ← pow_mul, Nat.mul_comm h]


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
