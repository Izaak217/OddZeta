module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixLoopWords
public import OddZeta.V3.LerchSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLoopSeries · v3.0.0

From converging geometric modes to the actual ordered polylogarithm
series, with an ordinary compact-interval majorant even at unit modulus.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Polylog.Point

open MeasureTheory

variable {x : ℂ} (h : Point x)

/-- The m-th positive geometric mode. -/
def modeForm (s m : ℕ) (t : ℝ) : ℂ := Curve.weight s t * h.trace.point t ^ m * dw t

/-- The extension of each mode is continuous. -/
theorem mode_cont (s m : ℕ) : Continuous (h.modeForm s m) :=
  ((weight_cont s).mul (h.trace.smooth.continuous.pow m)).mul dw_cont

/-- Remainder after N geometric terms in the weighted differential. -/
def tail (s N : ℕ) (t : ℝ) : ℂ := Curve.weight s t * h.form t * h.trace.point t ^ N

/-- Exact geometric splitting, valid even at the ordinary endpoints. -/
theorem sum_phase (s N : ℕ) (t : ℝ) :
    ∑ j ∈ range N, h.modeForm s (j+1) t = Curve.weight s t * h.form t - h.tail s N t := by
  have he : (∑ j ∈ range N, h.trace.point t ^ j) = (1 - h.trace.point t ^ N) / (1 - h.trace.point t) :=
    (eq_div_iff (sub_ne_zero.mpr (h.trace.ne_one t).symm)).mpr (geom_sum_mul_neg _ _)
  simp only [modeForm, pow_succ, ← sum_mul, ← mul_sum, he, tail, form]
  ring

/-- The geometric error is continuous for every truncation order. -/
theorem tail_cont (s N : ℕ) : Continuous (h.tail s N) :=
  ((weight_cont s).mul h.form_cont).mul (h.trace.smooth.continuous.pow N)

/-- Integrated remainder tends to zero. The proof discards the two endpoints
as a null set and uses a single continuous majorant on the compact interval. -/
theorem tail_limit (s : ℕ) :
    Tendsto (fun N => ∫ t in (0 : ℝ)..1, h.tail s N t) atTop (𝓝 0) := by
  have hb : IntegrableOn (fun t => ‖Curve.weight s t * h.form t‖) (Set.Ioo 0 1) :=
    ((weight_cont s).mul h.form_cont).norm.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hb' (N : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      ‖h.tail s N t‖ ≤ ‖Curve.weight s t * h.form t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [tail, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (h.interior ht).le)
  have hl : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      Tendsto (fun N => h.tail s N t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [tail, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h.interior ht)).const_mul
        (Curve.weight s t * h.form t)
  have he := tendsto_integral_of_dominated_convergence
    (F := h.tail s) (f := fun _ => 0) (fun t => ‖Curve.weight s t * h.form t‖)
    (fun N => (h.tail_cont s N).aestronglyMeasurable) hb hb' hl
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simpa using he


/-- Integration by parts on the original loop supplies every mode on
the shifted loop after the explicit scalar change of base point. -/
theorem mode_formula (s m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, h.modeForm (s+1) m t) =
      (-1:ℂ)^s * tau * (x^m / (m:ℂ)^(s+1)) := by
  have he : (∫ t in (0 : ℝ)..1, h.modeForm (s+1) m t) =
      (-x)^m * Curve.mode (s+1) m := by
    rw [Curve.mode,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only [modeForm,Curve.phase]
    rw [(h.trace_eq ht).eq_of_nhds,mul_pow]
    ring
  rw [he,Curve.mode_eval s m hm]
  have hm' : (-x)^m * (-1:ℂ)^m = x^m := by rw [← mul_pow,neg_mul_neg,mul_one]
  calc
    _ = (-1:ℂ)^s * tau * (((-x)^m * (-1:ℂ)^m)/(m:ℂ)^(s+1)) := by ring
    _ = _ := by rw [hm']

/-- The ordered polylogarithm series, including the potentially
conditionally convergent weight-one boundary, in the loop normalization. -/
theorem loop_limit (s : ℕ) :
    Tendsto (fun N => (-1:ℂ)^s * tau *
      ∑ j ∈ range N, x^(j+1) / ((j:ℂ)+1)^(s+1)) atTop (𝓝 (h.integral (s+1))) := by
  have he (N : ℕ) : (-1:ℂ)^s * tau *
      (∑ j ∈ range N, x^(j+1) / ((j:ℂ)+1)^(s+1)) =
      h.integral (s+1) - ∫ t in (0 : ℝ)..1, h.tail (s+1) N t := by
    rw [integral,← intervalIntegral.integral_sub (f := fun t => Curve.weight (s+1) t * h.form t)
      (((weight_cont (s+1)).mul h.form_cont).intervalIntegrable _ _)
      ((h.tail_cont (s+1) N).intervalIntegrable _ _)]
    simp_rw [← h.sum_phase]
    rw [intervalIntegral.integral_finsetSum (f := fun j => h.modeForm (s+1) (j+1))
      (fun j _ => (h.mode_cont _ _).intervalIntegrable _ _),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [h.mode_formula _ _ (Nat.succ_pos j),Nat.cast_succ]
  simp_rw [he]
  simpa using (h.tail_limit (s+1)).const_sub (h.integral (s+1))

/-- Unscaled ordinary limit, with an explicit curve period as its value. -/
theorem ordered (s : ℕ) :
    Tendsto (fun N => ∑ j ∈ range N, x^(j+1) / ((j:ℂ)+1)^(s+1)) atTop
      (𝓝 (h.integral (s+1) / ((-1:ℂ)^s * tau))) := by
  have hne : (-1:ℂ)^s * tau ≠ 0 := mul_ne_zero (by simp) tau_ne
  simpa only [mul_div_cancel_left₀ _ hne] using (h.loop_limit s).div_const ((-1:ℂ)^s*tau)

include h in
/-- Any value defined by this ordered limit lies in the original field. -/
theorem ordered_mem {s : ℕ} (hs : 0 < s) {v : ℂ}
    (hv : Tendsto (fun N => ∑ j ∈ range N, x^(j+1) / ((j:ℂ)+1)^s) atTop (𝓝 v)) :
    v ∈ curvePeriodField := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [tendsto_nhds_unique hv (h.ordered s)]
  exact curvePeriodField.div_mem (h.integral_mem _) (curvePeriodField.mul_mem
    (pow_mem (curvePeriodField.neg_mem curvePeriodField.one_mem) _) tau_mem)

include h in
/-- In the open disk this is the actual Lerch-series definition of Li. -/
theorem li_mem {s : ℕ} (hs : 0 < s) (hx : ‖x‖ < 1) :
    Lerch.li x s ∈ curvePeriodField :=
  h.ordered_mem hs (Lerch.summable_li hx s).hasSum.tendsto_sum_nat

end Polylog.Point

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
