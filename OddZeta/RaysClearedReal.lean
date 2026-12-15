module

import Batteries.Tactic.Lint
public import OddZeta.RaysExecutable
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysClearedReal · v0.3.1

The cleared error on a common witness also for dyadic intervals with arbitrary real endpoints.
-/

@[expose] public section

section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts Approx Real

variable {T : RowTheory Gamma ℚ_[2]}

/-- Executable corrected fraction at the original seventh-order grid. -/
def openingFraction (n : ℕ) (a : ℤ) : ℚ :=
  Search.row 4 n n + (a:ℚ)/signedGrid 1 n

/-- The reduced denominator coincides exactly with the one in the selection test. -/
theorem openingFraction_den (n : ℕ) (a : ℤ) :
    (openingFraction n a).den = seventhDen n 1 a := by
  change _ = correctedDen 4 1 0 n a
  rw [openingFraction,Search.row_eq,correctedDen,one_mul,Nat.add_zero]

/-- The sign convention in the normalized error is restored by the signed multiplier. -/
theorem openingFraction_error {n : ℕ} (hn : 0 < n) (a : ℤ) :
    |zetaReal 7 - (openingFraction n a:ℝ)| = |gridPhase 4 0 n-a| / gridSize n := by
  have hgp : 0 < (gridSize n:ℝ) := Nat.cast_pos.mpr (gridSize_pos hn)
  have hc : (openingFraction n a:ℝ) = Asym.corrected 4 n a := by
    rw [openingFraction,Search.row_eq,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,signedGrid_one,
      Asym.corrected]
    simp only [div_eq_mul_inv,mul_inv,← inv_pow,inv_neg,inv_one]
    ring
  rw [hc]
  simpa [abs_mul,abs_pow,abs_div,abs_of_pos hgp] using congrArg abs (corrected_error 4 hn a)

/-- The cleared-error estimate is uniform in every correction meeting the displayed
phase bounds and height comparison. The same row is used throughout. -/
theorem cleared_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, (n:ℝ)⁻¹ ≤ |gridPhase 4 0 n-a| →
      |gridPhase 4 0 n-a| ≤ 1 →
      |log (openingFraction n a).den/n - (14+4*log 2)| < ε/3 →
      |log (((openingFraction n a).den:ℝ)*|zetaReal 7 - (openingFraction n a:ℝ)|)/n -
        (14-6*log 2)| < ε := by
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hg := Metric.tendsto_nhds.mp grid_log_limit (ε/3) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/3 by positivity)),hg] with n hn hl hgrid a hlow hu hq
  rw [Real.dist_eq] at hgrid
  have hp : 0 < (n:ℝ) := by positivity
  have hgp : 0 < (gridSize n:ℝ) := Nat.cast_pos.mpr (gridSize_pos hn)
  have hqp : 0 < ((openingFraction n a).den:ℝ) := Nat.cast_pos.mpr (Rat.den_pos _)
  have hep : 0 < |gridPhase 4 0 n-a| := (inv_pos.mpr hp).trans_le hlow
  have ht₁ := div_le_div_of_nonneg_right (log_le_log (inv_pos.mpr hp) hlow) hp.le
  rw [log_inv,neg_div] at ht₁
  have ht₂ := div_nonpos_of_nonpos_of_nonneg (log_nonpos hep.le hu) hp.le
  rw [openingFraction_error hn,log_mul hqp.ne' (by positivity),log_div hep.ne' hgp.ne',
    add_div,sub_div]
  apply abs_lt.mpr
  constructor <;> linarith only [hl,ht₁,ht₂,abs_lt.mp hgrid,abs_lt.mp hq]

/-- Both nearest coordinates and their reduced-denominator cleared error on
one initial row. The block parameter may be any sufficiently large real number. -/
theorem cleared_real (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∃ (n : ℕ) (b a : ℤ), X ≤ n ∧ (n:ℝ) < 2*X ∧
      n.Coprime b.natAbs ∧ a ≠ 0 ∧
      X^(-1/2-ε) < |(n:ℝ)*zetaReal 7-b| ∧ |(n:ℝ)*zetaReal 7-b| ≤ X^(-1/2+ε) ∧
      X^(-1/2-ε) < |gridPhase 4 0 n-a| ∧ |gridPhase 4 0 n-a| ≤ X^(-1/2+ε) ∧
      |log (openingFraction n a).den/n - (14+4*log 2)| < ε ∧
      |log (((openingFraction n a).den:ℝ)*|zetaReal 7 - (openingFraction n a:ℝ)|)/n -
        (14-6*log 2)| < ε := by
  let η := min (1/2:ℝ) (ε/3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/2 := min_le_left _ _
  have hη₂ : η ≤ ε/3 := min_le_right _ _
  have hη₃ : η ≤ ε := by linarith only [he,hη₂]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cleared_uniform he)
  have hs := (seventh_weighted C E test ∅ opening_simple one_pos hη).1
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (N:ℝ),hs] with X hx hn hx'
  have hp := zero_lt_one.trans_le hx
  obtain ⟨_,n,m,hnl,hnu,_,hc,_,_,h⟩ := hx' 1 (by simp [sPart]) (fun _ => 1)
    (by simp [sPart]) (opening_units 1).1 (by simp [localMass])
  have hh (i : Fin 2) : X^(-1/2-η) < |seventh n i 0 - m i| ∧
      |seventh n i 0 - m i| ≤ X^(-1/2+η) := by
    rw [sub_eq_add_neg,← radius hp,← radius hp]
    exact ⟨(h i).2.2.2.1,(h i).2.2.2.2.1⟩
  have hb (i : Fin 2) : X^(-1/2-ε) < |seventh n i 0 - m i| ∧
      |seventh n i 0 - m i| ≤ X^(-1/2+ε) :=
    ⟨(rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hη₃ _)).trans_lt (hh i).1,
      (hh i).2.trans (rpow_le_rpow_of_exponent_le hx (by linarith only [hη₃]))⟩
  have hq : |log (openingFraction n (m 1)).den/n - (14+4*log 2)| < η := by
    rw [openingFraction_den]
    exact (h 1).2.2.2.2.2.2.2
  refine ⟨n,m 0,m 1,hnl,hnu,opening_coprime.mp hc,(h 1).2.1,
    (hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,hq.trans_le hη₃,
    hN n (Nat.cast_le.mp (hn.trans hnl)) (m 1) ?_ ?_ (hq.trans_le hη₂)⟩
  · rw [← one_div]
    refine (one_div_le_one_div_of_le hp hnl).trans ?_
    rw [one_div,← rpow_neg_one]
    exact (rpow_le_rpow_of_exponent_le hx (by linarith only [hη₁] :
      (-1:ℝ) ≤ -1/2-η)).trans (hh 1).1.le
  · exact (hh 1).2.trans (rpow_le_one_of_one_le_of_nonpos hx (by linarith only [hη₁]))

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
