module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryFourier
public import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordinary logarithm series at every point of the closed disk except one · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Filter
open scoped Topology ComplexConjugate

variable {z : ℂ}

/-- Ordered partial sums starting at the index zero. The zero term contributes zero. -/
def partialLog (z : ℂ) (n : ℕ) : ℂ := ∑ k ∈ range n, z ^ k / (k : ℂ)

/-- Dirichlet's test gives convergence even on the unit circle away from one. -/
theorem partialLog_exists (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    ∃ l : ℂ, Tendsto (fun n => ∑ k ∈ range n, z ^ (k + 1) / ((k : ℂ) + 1))
      atTop (𝓝 l) := by
  have hb (n : ℕ) : ‖∑ i ∈ range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    simp_rw [pow_succ, ← sum_mul]
    rw [norm_mul, geom_sum_eq hne, norm_div]
    have he : ‖z ^ n - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg z) hz (n := n)]
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (div_le_div_of_nonneg_right he (norm_nonneg _))
  have hm : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hc := hm.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    tendsto_one_div_add_atTop_nhds_zero_nat hb
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, hl.congr' (Eventually.of_forall fun n => ?_)⟩
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, one_div, mul_comm, div_eq_mul_inv]

/-- Identify the real part by Abel's theorem. This avoids any assertion of
absolute summability on the unit circle and any ambiguity about a logarithm branch. -/
theorem real_log_limit (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    Tendsto (fun n => partialLog z n + conj (partialLog z n))
      atTop (𝓝 (2 * Ordinary.logValue z)) := by
  obtain ⟨l, hl⟩ := partialLog_exists hz hne
  have h := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  rw [tendsto_map'_iff] at h
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt (s := Set.Iio (1 : ℝ)) (x := 1)).tendsto
  have ha : Tendsto (fun r : ℝ => li (z * r) 1) (𝓝[<] 1) (𝓝 l) := by
    have hh := ht.mul h
    rw [one_mul] at hh
    refine hh.congr' (Eventually.of_forall fun r => ?_)
    change (r : ℂ) * (∑' k : ℕ, z ^ (k + 1) / ((k : ℂ) + 1) * (r : ℂ) ^ k) = li (z * r) 1
    rw [li, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [mul_pow, pow_succ (r : ℂ), pow_one]
    ring
  have hr : Tendsto (fun r : ℝ => (li (z * r) 1).re) (𝓝[<] 1) (𝓝 l.re) :=
    (Complex.continuous_re.tendsto _).comp ha
  have hv : Tendsto (fun r : ℝ => z * (r : ℂ)) (𝓝[<] 1) (𝓝 z) := by
    simpa only [mul_one] using ht.const_mul z
  have hu := (((tendsto_const_nhds (x := (1 : ℂ))).sub hv).norm.log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))).neg
  have hr' : l.re = -Real.log ‖1 - z‖ := by
    refine tendsto_nhds_unique hr (hu.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr1 hr0
    have hrz : ‖z * (r : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact (mul_le_of_le_one_left (le_of_lt hr0) hz).trans_lt hr1
    rw [li_one hrz, Complex.neg_re, Complex.log_re]
  have hp : Tendsto (partialLog z) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    simp [partialLog, sum_range_succ']
  have hs := hp.add ((continuous_star.tendsto _).comp hp)
  change Tendsto (fun n => partialLog z n + conj (partialLog z n)) atTop (𝓝 (l + conj l)) at hs
  rw [Complex.add_conj, hr', Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg] at hs
  exact hs


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
