module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCost
public import OddZeta.SingleRowPair
/-! # OddZeta.SingleRowGlobal · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- The least cleared-error rate on the double grid is strictly positive
already at s=4. -/
theorem cost_two_pos {k : ℕ} (hk : 0 < k) : 0 < costRate k 1 := by
  rw [cost_two]
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith [Real.log_two_lt_d9]

/-- A fixed upper threshold on the least cleared error catches only a
bounded number of indices per dyadic block, including all early blocks. -/
theorem cost_bounded {k : ℕ} (hk : 0 < k) (e : ℕ) (T : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ X : ℕ,
      (((Ico X (2*X)).filter (fun n => least k 1 e n ≤ T)).card:ℝ) ≤ U := by
  let η := costRate k 1/2
  have hη : 0 < η := half_pos (cost_two_pos hk)
  obtain ⟨U,hU⟩ := single_cost hk one_pos e hη
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hU.and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (log T/η))).and
      (eventually_gt_atTop (0:ℕ))))
  refine ⟨max U N,le_max_of_le_right (Nat.cast_nonneg _),fun X => ?_⟩
  rcases le_or_gt N X with hx | hx
  · obtain ⟨⟨I,hi,h⟩,hl,hp⟩ := hN X hx
    refine le_trans ?_ (hi.trans (le_max_left _ _))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    by_contra hg
    obtain ⟨_,hq,hr⟩ := h n hn hg
    have hxn := (mem_Ico.mp hn).1
    have h1 := (abs_lt.mp hr).1
    have h2 : η < log (least k 1 e n)/n := by unfold η at h1 ⊢; linarith
    have h3 := (lt_div_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr (hp.trans_le hxn))).mp h2
    have h4 := (div_le_iff₀ hη).mp hl
    linarith only [h3,h4,log_le_log hq hb,mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hxn) hη.le]
  · refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
    rw [Nat.card_Ico,show 2*X-X=X by omega]
    exact (Nat.cast_le.mpr hx.le).trans (le_max_right _ _)

/-- The number of exceptional positive indices up to X is O(log X).
The bound holds for any fixed delay. -/
theorem cost_global {k : ℕ} (hk : 0 < k) (e : ℕ) (T : ℝ) :
    ∃ V : ℝ, ∀ X : ℕ, 2 ≤ X →
      (((Icc 1 X).filter (fun n => least k 1 e n ≤ T)).card:ℝ) ≤ V*log X := by
  obtain ⟨U,hu,h⟩ := cost_bounded hk e T
  refine ⟨2*U/log 2,fun X hx => ?_⟩
  let S := (Icc 1 X).filter (fun n => least k 1 e n ≤ T)
  have hm : Set.MapsTo (Nat.log 2) (S:Set ℕ) (range (Nat.log 2 X+1):Set ℕ) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (mem_Icc.mp (mem_filter.mp hn).1).2))
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ range (Nat.log 2 X+1), U := by
      refine sum_le_sum fun d _ => le_trans ?_ (h (2^d))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro n hn
      obtain ⟨hn0,rfl⟩ := mem_filter.mp hn
      change n ∈ (Icc 1 X).filter (fun n => least k 1 e n ≤ T) at hn0
      obtain ⟨hn1,hh⟩ := mem_filter.mp hn0
      have hp := (mem_Icc.mp hn1).1
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),?_⟩,hh⟩
      simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
      have hl := log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 X))
        (by exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega) : (2:ℝ)^(Nat.log 2 X) ≤ X)
      rw [log_pow] at hl
      have hs := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ) ≤ X)
      rw [div_mul_eq_mul_div,le_div_iff₀ h2]
      linarith only [mul_le_mul_of_nonneg_right hl hu,mul_le_mul_of_nonneg_right hs hu]

end OddZeta.SingleRow

#lint+ docBlameThm

