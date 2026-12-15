module

import Batteries.Tactic.Lint
public import OddZeta.RaysOpeningReal
public import OddZeta.JointEstimates
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysCleared · v0.3.1

The cleared error on the selected seventh-order row grows exponentially.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts Real

variable {T : RowTheory Gamma ℚ_[2]}

/-- The specified rational minimizer on the opening block with exact
denominator filters. -/
def chosen (X : ℕ) : ℕ :=
  Witness.select openingGraph ∅ seventhTrial seventhDen seventhCenter X 1 (fun _ => 1)

/-- The polynomial correction obtained by rational arithmetic at the chosen index. -/
def chosenInteger (X : ℕ) : ℤ := corrections seventhTrial (chosen X) 1

/-- The selected reduced fraction before taking its denominator. -/
def chosenFraction (X : ℕ) : ℚ :=
  Kernel.R 4 (chosen X) (chosen X) + (chosenInteger X:ℚ)/signedGrid 1 (chosen X)

/-- The exact height test is on the denominator of this fraction. -/
theorem chosen_den (X : ℕ) :
    seventhDen (chosen X) 1 (chosenInteger X) = (chosenFraction X).den := by
  change correctedDen 4 1 0 _ _ = _
  rw [correctedDen, one_mul,Nat.add_zero,chosenFraction]

/-- The rational fraction agrees with the signed correction in the original formula. -/
theorem chosen_cast (X : ℕ) :
    (chosenFraction X:ℝ) = Asym.corrected 4 (chosen X) (chosenInteger X) := by
  rw [chosenFraction,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,signedGrid_one,Asym.corrected]
  simp only [div_eq_mul_inv,mul_inv,← inv_pow,inv_neg,inv_one]
  ring

/-- Normalized grid error on the chosen row. -/
def chosenError (X : ℕ) : ℝ :=
  |gridPhase 4 0 (chosen X) - chosenInteger X|

/-- The estimates used below apply to one deterministic choice for all
epsilon, even in the denominator term. -/
theorem chosen_estimates (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, X ≤ chosen X ∧
      (X:ℝ)^(-1/2-ε) < chosenError X ∧ chosenError X ≤ (X:ℝ)^(-1/2+ε) ∧
      |log (chosenFraction X).den/chosen X - (14 + 4*log 2)| < ε := by
  have h := (seventh_weighted C E test ∅ opening_simple one_pos hε).2
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with X hx hp
  obtain ⟨_,hn,_,_,_,_,he⟩ := hx 1 (by simp [sPart]) (fun _ => 1)
    (by simp [sPart]) (opening_units X).1 (opening_units X).2
  obtain ⟨_,_,_,hl,hu,_,_,hq⟩ := he 1
  rw [sub_eq_add_neg,← opening_power hp,← opening_power hp,← chosen_den]
  exact ⟨(mem_Ico.mp hn).1,hl,hu,hq⟩

/-- The logarithmic rate of the initial diagonal grid spacing. -/
theorem grid_log_limit :
    Tendsto (fun n : ℕ => log (gridSize n)/n) atTop (𝓝 (10*log 2)) := by
  have hc := bin_limit (by decide : 2 ≤ 2)
  rw [show binRate 2 = 2*log 2 by norm_num [binRate]] at hc
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((hl.const_mul 4).sub h₂).add (hc.const_mul 5)
  rw [show (4:ℝ)*0-0+5*(2*log 2) = 10*log 2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp := Nat.centralBinom_pos n
  rw [gridSize_real,log_mul (by positivity) (by positivity),log_div (by positivity)
    (by positivity),log_pow,log_pow,← Nat.centralBinom_eq_two_mul_choose]
  push_cast
  ring

/-- The logarithm of the phase error is negligible relative to the chosen index. -/
theorem chosen_error_limit (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) :
    Tendsto (fun X => log (chosenError X) / chosen X) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => -(log n / n)) atTop (𝓝 0) := by simpa using hl.neg
  have he := chosen_estimates C E test (by norm_num : (0:ℝ) < 1/2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn tendsto_const_nhds
  · filter_upwards [he,eventually_gt_atTop (0:ℕ)] with X h hp
    have h₁ := h.2.1
    have hx : 0 < (X:ℝ) := by positivity
    have hm := log_le_log (by positivity) h₁.le
    rw [show (-1:ℝ)/2-1/2 = -1 by ring,rpow_neg_one,log_inv] at hm
    exact (neg_le_neg (div_le_div_of_nonneg_left
      (log_nonneg (Nat.one_le_cast.mpr hp)) hx (Nat.cast_le.mpr h.1))).trans
        ((neg_div _ _).symm.le.trans (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)))
  · filter_upwards [he,eventually_gt_atTop (0:ℕ)] with X h hp
    have hl' := h.2.1
    have hu := h.2.2.1
    rw [show (-1:ℝ)/2+1/2 = 0 by ring,rpow_zero] at hu
    exact div_nonpos_of_nonpos_of_nonneg (log_nonpos ((show (0:ℝ) ≤ _ by positivity).trans hl'.le) hu) (Nat.cast_nonneg _)

/-- The formula for the logarithmic growth after clearing the selected
reduced denominator. This is positive exponential growth. -/
theorem cleared_limit (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) :
    Tendsto (fun X : ℕ => log (((chosenFraction X).den:ℝ) *
      |zetaReal 7 - (chosenFraction X:ℝ)|) / chosen X)
      atTop (𝓝 (14 - 6*log 2)) := by
  have hc := chosen_estimates C E test one_pos
  have ht : Tendsto chosen atTop atTop :=
    tendsto_atTop_mono' _ (hc.mono fun _ h => h.1) tendsto_id
  have hq : Tendsto (fun X => log (chosenFraction X).den/chosen X) atTop
      (𝓝 (14 + 4*log 2)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [chosen_estimates C E test hε] with X hX
    rw [Real.dist_eq]
    exact hX.2.2.2
  have h := (hq.add (chosen_error_limit C E test)).sub (grid_log_limit.comp ht)
  rw [show (14:ℝ) + 4*log 2 + 0 - 10*log 2 = 14 - 6*log 2 by ring] at h
  apply h.congr'
  filter_upwards [hc,eventually_gt_atTop (0:ℕ)] with X hX hp
  have hpos := hp.trans_le hX.1
  have hqpos : 0 < ((chosenFraction X).den:ℝ) := Nat.cast_pos.mpr (Rat.den_pos _)
  have hgp : 0 < (gridSize (chosen X):ℝ) := Nat.cast_pos.mpr (gridSize_pos hpos)
  have hep : 0 < chosenError X := lt_trans (by positivity) hX.2.1
  have hd : |zetaReal 7 - (chosenFraction X:ℝ)| = chosenError X / gridSize (chosen X) := by
    rw [chosen_cast]
    simpa [chosenError,abs_mul,abs_pow,abs_div,abs_of_pos hgp] using
      congrArg abs (corrected_error 4 hpos (chosenInteger X))
  rw [hd,log_mul hqpos.ne' (by positivity),log_div hep.ne' hgp.ne']
  simp only [Function.comp_apply]
  ring

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
