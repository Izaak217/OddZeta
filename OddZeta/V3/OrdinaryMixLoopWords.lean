module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixLoop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLoopWords · v3.0.0

Bernoulli-weighted loops as literal iterated integrals in the original
curve-period field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Polylog.Point

open Polynomial MeasureTheory

variable {x : ℂ} (h : Point x)

/-- The continuous extension of the second pullback. -/
def form (t : ℝ) : ℂ := h.trace.point t * dw t / (1-h.trace.point t)

/-- The logarithmic differential along the loop is independent of the base point. -/
theorem pull_B {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : h.trace.pull B t = dw t := by
  rw [Trace.pull_B,h.derivative ht,mul_div_cancel_left₀ _ (h.trace.ne_zero _)]

/-- The second form along the loop is dz/(1-z). -/
theorem pull_A {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : h.trace.pull A t = h.form t := by
  rw [Trace.pull_A,h.derivative ht,form]

/-- The second pullback admits a continuous extension. -/
theorem form_cont : Continuous h.form :=
  (h.trace.smooth.continuous.mul dw_cont).div (continuous_const.sub h.trace.smooth.continuous)
    (fun t => sub_ne_zero.mpr (h.trace.ne_one t).symm)

/-- All iterated logarithmic words agree with those of the original loop. -/
theorem word_B (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    h.trace.word (List.replicate j B) t = loop.word (List.replicate j B) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,Trace.word_cons,Trace.word_cons]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht.1] at hu
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
    dsimp only
    rw [h.pull_B hu',loop_B,ih hu']

/-- A power of the logarithm in the integral corresponds to a divided
power in the iterated word. -/
theorem weighted_word (j : ℕ) :
    (∫ t in (0 : ℝ)..1, w t ^ j * h.form t) =
      (j.factorial : ℂ) * h.trace.word (A :: List.replicate j B) 1 := by
  rw [Trace.word_cons,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [h.pull_A ht,h.word_B j ht,repeated_B]
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- The Bernoulli-weighted loop integral. -/
def integral (s : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, Curve.weight s t * h.form t

/-- The same algebraic coefficients work for every base point. -/
theorem weight_sum (s : ℕ) (t : ℝ) :
    Curve.weight s t * h.form t =
      ∑ j ∈ (normalizedBernoulli s).support, scalar s j * (w t ^ j * h.form t) := by
  conv_lhs =>
    rw [Curve.weight,(normalizedBernoulli s).as_sum_support_C_mul_X_pow,map_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_pow,aeval_C,aeval_X,div_pow,scalar]
  change tau ^ s * (((normalizedBernoulli s).coeff j : ℂ) * _) * _ = _
  ring

/-- Membership is witnessed by concrete iterated words on the very same
smooth affine curve and algebraic endpoint x. -/
theorem integral_mem (s : ℕ) : h.integral s ∈ curvePeriodField := by
  unfold integral
  simp_rw [h.weight_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine curvePeriodField.sum_mem fun j _ => ?_
    rw [intervalIntegral.integral_const_mul,h.weighted_word]
    exact curvePeriodField.mul_mem (scalar_mem s j)
      (curvePeriodField.mul_mem (natCast_mem curvePeriodField _) (h.trace.word_mem _))
  · intro j _
    have hc : Continuous w := continuous_iff_continuousAt.mpr fun u =>
      (w_hasDeriv u).continuousAt
    exact (continuous_const.mul ((hc.pow j).mul h.form_cont)).intervalIntegrable _ _

end Polylog.Point

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
