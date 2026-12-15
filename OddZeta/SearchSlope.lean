module

import Batteries.Tactic.Lint
public import OddZeta.SearchRowsKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchSlope · v0.3.1

Monotonicities of the first-coefficient slope and exact tail normalization.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel PowerSeries

/-- The slope increases strictly in the order. -/
theorem slope_rise {u : ℕ} (hu : 0 < u) : StrictMono (fun n => slope n u) := by
  apply strictMono_nat_of_lt_succ
  intro n
  dsimp only [slope]
  rw [sum_range_succ (n := n+1)]
  have he : 2 / (2 * (u:ℚ) + ↑(n+1:ℕ)) < 2 / (2 * (u:ℚ) + n) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    gcongr
    exact Nat.lt_succ_self n
  linarith only [he, show (0:ℚ) < 1/((u+(n+1):ℕ):ℚ) by positivity]

/-- At the initial pole alone the decrease dominates the negative centered term. -/
theorem initial_drop (n : ℕ) {u : ℕ} (hu : 0 < u) :
    2 / (2*(u:ℚ)+n) - 2 / (2*((u+1:ℕ):ℚ)+n) < 4 / (u:ℚ) - 4 / ((u+1:ℕ):ℚ) := by
  have hlt : (u:ℚ) * ((u+1:ℕ):ℚ) < (2*(u:ℚ)+n) * (2*((u+1:ℕ):ℚ)+n) := by
    have hne : 0 < (u:ℚ) := by exact_mod_cast hu
    have hn : 0 ≤ (n:ℚ) := by positivity
    refine (mul_lt_mul_of_pos_right
      (show (u:ℚ) < 2*(u:ℚ)+n by linarith) (by positivity : 0 < ((u+1:ℕ):ℚ))).trans_le ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    linarith
  rw [div_sub_div _ _ (by positivity) (by positivity),
    div_sub_div _ _ (by positivity) (by positivity)]
  have h₁ : 2*(2*((u+1:ℕ):ℚ)+n) - (2*(u:ℚ)+n)*2 = 4 := by push_cast; ring
  have h₂ : 4*((u+1:ℕ):ℚ) - (u:ℚ)*4 = 4 := by push_cast; ring
  rw [h₁, h₂]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) hlt

/-- The slope decreases strictly along a row. -/
theorem slope_fall (n : ℕ) : StrictAnti (fun j => slope n (j+1)) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  dsimp only [slope]
  rw [sum_range_succ', sum_range_succ', Nat.add_zero, Nat.add_zero]
  have h : (∑ i ∈ range n, (1:ℚ) / ((j+1+1+(i+1):ℕ):ℚ)) ≤
      ∑ i ∈ range n, (1:ℚ) / ((j+1+(i+1):ℕ):ℚ) := by
    apply sum_le_sum
    intro i _
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : j+1+(i+1) ≤ j+1+1+(i+1))
  have h' := initial_drop n (Nat.succ_pos j)
  rw [← mul_one_div 4, ← mul_one_div 4] at h'
  simp only [Nat.add_zero, show j+2 = j+1+1 by omega]
  linarith only [h, h']

/-- Sign of the endpoint normalization over the reals. -/
theorem Z_ratio (n : ℕ) : (Z n:ℝ) / |(Z n:ℝ)| = (-1:ℝ)^n := by
  have hn : 0 < (n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [Z]
  push_cast
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hn,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  field_simp

/-- The two series at any start are exact signed differences from their rational rows. -/
theorem normalized_sum (k n j : ℕ) :
    HasSum (fun i : ℕ => if j ≤ i then ((coeff k (G n (i+1)) / |Z n| : ℚ):ℝ) else 0)
      ((scale k:ℝ) * (-1:ℝ)^n * (zetaReal (k+3) - R k (j+1) n)) := by
  rw [← hasSum_nat_add_iff' j, sum_eq_zero (fun i h => ite_eq_right
    (not_le.mpr (mem_range.mp h))), sub_zero]
  have hf := (J_hasSum k n (Nat.succ_pos j)).mul_left ((scale k:ℝ) / |(Z n:ℝ)|)
  have hs : (scale k:ℝ) ≠ 0 := by exact_mod_cast (scale_pos k).ne'
  have he : (scale k:ℝ) / |(Z n:ℝ)| * ((Z n:ℝ) * (zetaReal (k+3) - R k (j+1) n)) =
      (scale k:ℝ) * (-1:ℝ)^n * (zetaReal (k+3) - R k (j+1) n) := by
    rw [← Z_ratio]
    ring
  rw [he] at hf
  refine hf.congr_fun (fun i => ?_)
  rw [ite_eq_left (by omega : j ≤ i+j), show i+j+1 = j+1+i by omega, term]
  push_cast
  field_simp

end OddZeta.Search

#lint+ docBlameThm
