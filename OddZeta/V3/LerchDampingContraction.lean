module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A flexible contraction bound for the projected logarithm · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


variable {A B : ℝ}

/-- Sum of the geometric majorants of the two tails relative to the leading term.
It equals (1 + AB/(B-1))/(B(A-1)) when A and B are greater than one. -/
def tailRatio (A B : ℝ) := (1 - A⁻¹)⁻¹ * (A⁻¹ / B + (B - 1)⁻¹)

/-- This allows every real multiplier B ≥ 3. A may be as small as any value
strictly above 8/3 at the chosen embedding. -/
theorem tailRatio_lt_one (hA : 8 / 3 < A) (hB : 3 ≤ B) : tailRatio A B < 1 := by
  have h1 : 1 < A := by linarith
  have ha : 0 < A := by linarith
  have hb : 0 < B - 1 := by linarith
  have h0 : 0 < 1 - A⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
  have hu : A⁻¹ / B ≤ A⁻¹ / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hB
  have hv : (B - 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [tailRatio, inv_mul_lt_iff₀ h0, mul_one]
  refine lt_of_le_of_lt (add_le_add hu hv) ?_
  field_simp
  linarith

/-- The usual geometric comparison for a complex series gives both convergence
and an explicit upper bound on the norm of the sum. -/
theorem geometric_bound {r K : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ r ^ n * K) :
    Summable f ∧ ‖∑' n, f n‖ ≤ (1 - r)⁻¹ * K := by
  have hg := (summable_geometric_of_lt_one hr hr').mul_right K
  have hs := Summable.of_norm_bounded hg hf
  refine ⟨hs, (norm_tsum_le_tsum_norm hs.norm).trans ?_⟩
  have hb := hs.norm.tsum_le_tsum hf hg
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hr'] at hb
  exact hb

/-- Contraction on two one-sided tails. Supplying the ratio inequality separately
permits improvements of the numerical constants in small exceptional cases. -/
theorem contraction_of_ratio (hA : 1 < A) (hR : tailRatio A B < 1)
    (x : ℂ) (hx : x ≠ 0) (u v : ℕ → ℂ)
    (hu : ∀ n, ‖u n‖ ≤ A⁻¹ ^ n * (‖x‖ * (A⁻¹ / B)))
    (hv : ∀ n, ‖v n‖ ≤ A⁻¹ ^ n * (‖x‖ * (B - 1)⁻¹)) :
    x + (∑' n, u n) + (∑' n, v n) ≠ 0 := by
  have ha : 0 ≤ A⁻¹ := inv_nonneg.mpr (by linarith)
  have ht := inv_lt_one_of_one_lt₀ hA
  have hu' := (geometric_bound ha ht u hu).2
  have hv' := (geometric_bound ha ht v hv).2
  have hbound : ‖(∑' n, u n) + ∑' n, v n‖ < ‖x‖ := by
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add hu' hv')) ?_
    calc
      _ = ‖x‖ * tailRatio A B := by unfold tailRatio; ring
      _ < _ := by simpa only [mul_one] using mul_lt_mul_of_pos_left hR (norm_pos_iff.mpr hx)
  intro h
  rw [add_assoc] at h
  rw [eq_neg_of_add_eq_zero_right h, norm_neg] at hbound
  exact (lt_irrefl _ hbound)

/-- The standard input in (4), with flexible primitive mass constant. -/
theorem contraction (hA : 8 / 3 < A) (hB : 3 ≤ B)
    (x : ℂ) (hx : x ≠ 0) (u v : ℕ → ℂ)
    (hu : ∀ n, ‖u n‖ ≤ A⁻¹ ^ n * (‖x‖ * (A⁻¹ / B)))
    (hv : ∀ n, ‖v n‖ ≤ A⁻¹ ^ n * (‖x‖ * (B - 1)⁻¹)) :
    x + (∑' n, u n) + (∑' n, v n) ≠ 0 :=
  contraction_of_ratio (by linarith : 1 < A) (tailRatio_lt_one hA hB) x hx u v hu hv

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
