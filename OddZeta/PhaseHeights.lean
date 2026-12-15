module

import Batteries.Tactic.Lint
public import OddZeta.PhaseMinors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseHeights · v0.3.1

Small coefficients of the leading binary form and its value at the true slope.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Matrix Finset
open scoped Topology


variable {Z X k b c d : ℝ} {n m : Fin 5 → ℤ}

set_option maxHeartbeats 700000 in
/-- Bound the three unit rows by the reciprocal of the smallest width. -/
theorem unit_control (s : Sizes Z X k c d) (b : ℝ) {j : Fin 6} (hj : 3 ≤ j.val)
    (t : Fin 6) :
    |shear k b c (d/c) j t| ≤ (Z^2 * X^2) * widths Z X t := by
  have hz : 2 ≤ Z := by linarith [s.large]
  have h0 : 1 ≤ Z := by linarith
  have hp : 0 < Z := by linarith
  have hx := s.start
  have hx' : 0 < X := by linarith
  have h : 1 ≤ Z^2 * X^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h0) (one_le_pow₀ hx)
  have hu : Z^2 ≤ Z^2 * X^2 * (Z^4/X^2) := by
    rw [show Z^2 * X^2 * (Z^4/X^2) = Z^2 * Z^4 by field_simp]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h0)
  have ha : |k| ≤ Z^2 := s.slope.trans (le_self_pow₀ h0 (by decide))
  have hb : |-2*k| ≤ Z^2 := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),sq]
    gcongr
    exact s.slope
  have hc : |k^2| ≤ Z^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) s.slope _
  have hi := (one_le_pow₀ h0 (n := 2)).trans hu
  have hn := one_le_mul_of_one_le_of_one_le h
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h0 hx) (n := 2))
  have hc' : k^2 ≤ Z^2 := by simpa using hc
  have hb' : 2 * |k| ≤ Z^2 := by simpa using hb
  fin_cases j <;> first | (exfalso; exact absurd hj (by decide)) | (fin_cases t <;> simp [shear,widths] <;> first | positivity | exact hi | exact hn | exact ha.trans hu | exact hc'.trans hu | exact hb'.trans hu)

/-- The special first row takes the leading form at the true slope. -/
theorem top_direction (k b c q : ℝ) :
    direction k ᵥ* shear k b c q = ![0,0,0,1,0,0] := by
  rw [direction,add_vecMul,add_vecMul,smul_vecMul,smul_vecMul,top_row,top_row,top_row]
  funext j
  fin_cases j <;> simp [shear]; ring

/-- The height of each integral leading coefficient is at most Z to the sixteenth. -/
theorem minor_height (s : Sizes Z X k c d) (p : ∀ i, Close Z X k b c d (n i) (m i))
    {j : Fin 6} (hj : 3 ≤ j.val) :
    |(minor n m j:ℝ)| ≤ Z^16 := by
  rw [cast_minor]
  have hx : 0 < X := zero_lt_one.trans_le s.start
  have hz : 0 < Z := by linarith [s.large]
  refine (border_bound s p _ (Z^2*X^2) (by rw [top_row]; exact unit_control s b hj)).trans ?_
  calc
    _ = 720 * Z^15 := by field_simp
    _ ≤ Z * Z^15 := mul_le_mul_of_nonneg_right s.large (by positivity)
    _ = Z^16 := by ring

/-- The value at the slope loses two powers of the large scale. -/
theorem minor_small (s : Sizes Z X k c d) (p : ∀ i, Close Z X k b c d (n i) (m i)) :
    |(minor n m 3:ℝ) + k * minor n m 4 + k^2 * minor n m 5| ≤ Z^14/X^2 := by
  rw [← eval_direction]
  have hx : 0 < X := zero_lt_one.trans_le s.start
  have hz : 1 ≤ Z := by linarith [s.large]
  have hp : 0 < Z := by linarith
  have ht : ∀ j, |(direction k ᵥ* shear k b c (d/c)) j| ≤ 1 * widths Z X j := by
    rw [top_direction]
    have h' := one_le_mul_of_one_le_of_one_le (hz.trans (le_abs_self _)) (s.start.trans (le_abs_self _))
    intro j
    fin_cases j <;> simp [widths] <;> first | positivity | exact h'
  refine (border_bound s p _ 1 ht).trans ?_
  rw [one_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right s.large
    (by positivity : 0 ≤ Z^13)).trans_eq (by ring)) (sq_nonneg _)

end OddZeta.Search.Phase
end

#lint+ docBlameThm
