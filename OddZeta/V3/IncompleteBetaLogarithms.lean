module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaFractions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complementary incomplete beta values are algebraic logarithm combinations · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


open Beta

variable {q m n : ℕ} {s t : ℝ} {B : IntermediateField ℚ ℂ}

/-- The complementary rational integral equals the endpoint difference
of a sum of principal logarithms for any real upper limit on this ray. -/
theorem elementary_integral (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (hs : 0 ≤ s) :
    ((∫ x in (0 : ℝ)..s, elementary q m x : ℝ) : ℂ) =
      logPrimitive q m s - logPrimitive q m 0 := by
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hs]
    exact fun _ hx ↦ logPrimitive_deriv hq hm hmq hx.1
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    have hc : ContinuousOn (elementary q m) (Icc 0 s) := by
      unfold elementary
      refine (continuousOn_const.mul (continuousOn_id.pow _)).div
        (continuousOn_const.add (continuousOn_id.pow _)) ?_
      intro x hx
      have := hx.1
      dsimp
      positivity
    exact Complex.continuous_ofReal.comp_continuousOn hc

/-- Actual complementary incomplete beta values at real endpoints. -/
theorem entry_log (hq : 0 < q) (hm : 0 < m) (hs : m+n = q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    entry ((m : ℚ)/q) ((n : ℚ)/q) t =
      logPrimitive q m (upper q t) - logPrimitive q m 0 := by
  rw [entry,Rat.cast_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Rat.cast_natCast,
    (complementary_substitute hq hm hs ht).2,
    elementary_integral hq hm (by omega) (upper_pos q ht).le]

/-- Each logarithm has a nonzero algebraic argument at every nonnegative
algebraic endpoint, including the initial point. -/
theorem logPrimitive_mem (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (q m : ℕ) (hs : 0 ≤ s) (ha : (s : ℂ) ∈ algebraicClosure ℚ ℂ) :
    logPrimitive q m s ∈ B := by
  let A := algebraicClosure ℚ ℂ
  refine B.sum_mem fun k _ ↦ B.mul_mem (B.neg_mem (B.toSubfield.pow_mem (hB (root_mem k)) m)) ?_
  exact hlog _ (A.sub_mem ha (root_mem k)) (by simpa using no_pole k hs one_pos)

/-- Every complementary pair contributes no new element over the field
of algebraic numbers and their principal logarithms. -/
theorem complementary_mem (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hq : 0 < q) (hm : 0 < m) (hs : m+n = q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry ((m : ℚ)/q) ((n : ℚ)/q) t ∈ B := by
  rw [entry_log hq hm hs ht]
  exact B.sub_mem (logPrimitive_mem hB hlog q m (upper_pos q ht).le
    (upper_algebraic hq ht ht')) (logPrimitive_mem hB hlog q m le_rfl (by simp))

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
