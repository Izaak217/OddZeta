module

import Batteries.Tactic.Lint
public import OddZeta.SearchFrame
public import OddZeta.SearchRowsKernel
public import OddZeta.SearchPath
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRatio · v0.3.1

Exact identities for the first two coefficients of every intermediate normalized kernel.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- The scaled kernel starts with the reciprocal of the signed base. -/
theorem kernel_zero (j : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff 0 (kernel j u) = (SingleRow.signedBase j u)⁻¹ := by
  have he : coeff 0 (F j u) = Den.factor j u ^ 4 := by
    apply Rat.cast_injective (α := ℝ)
    rw [← massF, massF_formula j hu, Den.factor]
    push_cast
    rfl
  have hs := Box.signed_ne j hu
  have hz := Z_ne j
  rw [kernel, coeff_C_mul, he]
  field_simp
  linear_combination SingleRow.base_factor j hu

/-- The logarithmic derivative of the normalized kernel. -/
theorem kernel_one (j : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff 1 (kernel j u) = firstLog j u * coeff 0 (kernel j u) := by
  rw [kernel, coeff_C_mul, coeff_C_mul, first_F j hu, firstLog]
  ring

/-- The constant term of the normalized kernel is nonzero. -/
theorem kernel_ne (j : ℕ) {u : ℕ} (hu : 0 < u) : coeff 0 (kernel j u) ≠ 0 := by
  rw [kernel_zero j hu]
  exact inv_ne_zero (Box.signed_ne j hu)

namespace Box

/-- Relative constant term as a rational ratio of signed integer grids. -/
theorem transition_zero {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    coeff 0 (b.transition j u) = SingleRow.signedBase b.lo b.left /
      SingleRow.signedBase j u := by
  have hu := hb.2.2.1.trans_le h.2.2.1
  have hs := signed_ne b.lo hb.2.2.1
  have he := congrArg (coeff 0) (transition_eq hb h.1 h.2.2.1)
  rw [kernel_zero j hu, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
    kernel_zero _ hb.2.2.1] at he
  rw [inv_mul_eq_iff_eq_mul₀ hs] at he
  rw [he, div_eq_mul_inv]

/-- Relative derivative from the two endpoint sums. -/
theorem transition_one {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    coeff 1 (b.transition j u) = coeff 0 (b.transition j u) *
      (firstLog j u - firstLog b.lo b.left) := by
  have hu := hb.2.2.1.trans_le h.2.2.1
  have he := congrArg (coeff 1) (transition_eq hb h.1 h.2.2.1)
  have ht := congrArg (coeff 0) (transition_eq hb h.1 h.2.2.1)
  rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff] at ht
  rw [coeff_one_mul, ← coeff_zero_eq_constantCoeff, kernel_one _ hb.2.2.1,
    kernel_one _ hu, ← ht] at he
  apply mul_left_cancel₀ (kernel_ne b.lo hb.2.2.1)
  linear_combination he

/-- Simultaneous integrality of the intermediate ratio and its derivative,
with the latter costing one additional lcm. -/
theorem transition_clear {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    (b.common:ℚ)^5 * coeff 0 (b.transition j u) ∈ whole ∧
      (b.common:ℚ)^6 * coeff 1 (b.transition j u) ∈ whole := by
  have he := clear_ratio hb h
  rw [transition_one hb h, transition_zero hb h]
  refine ⟨he, ?_⟩
  convert whole.mul_mem he (clear_log hb h) using 1
  ring

end Box

end OddZeta.Search

#lint+ docBlameThm
