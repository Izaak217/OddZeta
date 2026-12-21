module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixLoopWords
public import OddZeta.V3.DepthBracket
public import OddZeta.V3.LerchSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixDepthTransport · v3.0.0

Transport of ordinary endpoint values through a two-step differential
recursion on a smooth loop in the twice-punctured affine line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Depth

open Filter Finset Topology Lerch

open Curve Binary OrdinaryMix.Polylog MeasureTheory

namespace Transport

variable {x : ℂ} {t : ℝ} {h : Point x} {f y z : ℝ → ℂ}

/-- The letters as actual affine differentials on the punctured line. -/
def differential (b : Letter) : List (Coord × Coord) := if b then Curve.B else Curve.A

/-- Continuous representatives of their pullbacks on the closed loop. -/
def form (h : Point x) (b : Letter) : ℝ → ℂ := if b then dw else h.form

/-- Continuity includes the two algebraic endpoints. -/
theorem form_cont (h : Point x) (b : Letter) : Continuous (form h b) := by
  cases b
  · exact h.form_cont
  · exact dw_cont

/-- Attach the listed outer integrations to the function f. -/
def attach (h : Point x) (f : ℝ → ℂ) : List Letter → ℝ → ℂ
  | [], t => f t
  | b :: w, t => ∫ u in (0:ℝ)..t, form h b u * attach h f w u

/-- An attached primitive remains continuous all the way to the endpoints. -/
theorem attach_cont (h : Point x) (hf : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (w : List Letter) : ContinuousOn (attach h f w) (Set.Icc (0:ℝ) 1) := by
  induction w with
  | nil => exact hf
  | cons b w ih =>
    have hi := ((form_cont h b).continuousOn.mul ih).intervalIntegrable_of_Icc
      zero_le_one (μ := volume)
    have hu := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hu

/-- A constant inner function gives the ordinary iterated-integral word. -/
theorem attach_one (h : Point x) (w : List Letter) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    attach h (fun _ => 1) w t = h.trace.word (w.map differential) t := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    rw [attach,List.map_cons,Trace.word_cons]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht.1] at hu
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
    dsimp only
    rw [ih hu']
    cases b
    · exact congrArg (fun v => v * _) (h.pull_A hu').symm
    · exact congrArg (fun v => v * _) (h.pull_B hu').symm

/-- The input is continuous, and even after arbitrary further outer
integrations its endpoint lies in the original field. -/
structure Known (h : Point x) (f : ℝ → ℂ) : Prop where
  /-- Continuity of the actual input function. -/
  cont : ContinuousOn f (Set.Icc (0:ℝ) 1)
  /-- The endpoint test for all possible continuations. -/
  endpoint : ∀ w : List Letter, attach h f w 1 ∈ curvePeriodField

/-- Initial case from the literal affine-curve generators. -/
theorem one (h : Point x) : Known h (fun _ => 1) := by
  refine ⟨continuousOn_const,fun w => ?_⟩
  rw [attach_one h w ⟨zero_le_one,le_rfl⟩]
  exact h.trace.word_mem _

/-- One differential step on the closed interval. -/
def Step (h : Point x) (b : Letter) (f y : ℝ → ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt y (form h b t * f t) t

variable {b : Letter}

/-- The differentiated function is continuous on the integration segment. -/
theorem Step.cont (hy : Step h b f y) : ContinuousOn y (Set.Icc (0:ℝ) 1) :=
  fun t ht => (hy t ht).continuousAt.continuousWithinAt

/-- Split off the unknown integration constant before every subsequent
word of outer integrations. -/
theorem Step.split (hy : Step h b f y) (hf : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (w : List Letter) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    attach h y w t = y 0 * attach h (fun _ => 1) w t + attach h f (w ++ [b]) t := by
  induction w generalizing t with
  | nil =>
    simp only [attach,List.nil_append,mul_one]
    have hi : ContinuousOn (fun u => form h b u * f u) (Set.Icc 0 t) :=
      ((form_cont h b).continuousOn.mul hf).mono (Set.Icc_subset_Icc_right ht.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := y)
      (f' := fun u => form h b u * f u)
      (fun u hu => hy u (by rw [Set.uIcc_of_le ht.1] at hu; exact ⟨hu.1,hu.2.trans ht.2⟩))
      (hi.intervalIntegrable_of_Icc ht.1),add_sub_cancel]
  | cons a w ih =>
    rw [List.cons_append,attach,attach,attach,← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht.1] at hu
      dsimp only
      rw [ih ⟨hu.1,hu.2.trans ht.2⟩]
      ring
    · apply ContinuousOn.intervalIntegrable_of_Icc ht.1
      exact (continuousOn_const.mul ((form_cont h a).continuousOn.mul
        (attach_cont h continuousOn_const w))).mono (Set.Icc_subset_Icc_right ht.2)
    · apply ContinuousOn.intervalIntegrable_of_Icc ht.1
      exact ((form_cont h a).continuousOn.mul (attach_cont h hf _)).mono
        (Set.Icc_subset_Icc_right ht.2)

/-- If the next logarithmic primitive returns to its initial value then
the integration constant is determined by division by the Tate period.
This step uses only ordinary smooth loops, with no tangential endpoints. -/
theorem Known.next (hf : Known h f) (hy : Step h b f y) (hz : Step h Letter.Z y z)
    (he : z 1 = z 0) : Known h y := by
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h₀ : attach h y [Letter.Z] 1 = 0 := by
    change (∫ u in (0:ℝ)..1, form h Letter.Z u * y u) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := z)
      (fun u hu => hz u (by rwa [Set.uIcc_of_le zero_le_one] at hu))
      (((form_cont h Letter.Z).continuousOn.mul hy.cont).intervalIntegrable_of_Icc zero_le_one),
      he,sub_self]
  have htau : attach h (fun _ => 1) [Letter.Z] 1 = tau := by
    rw [attach_one h _ ht]
    exact (h.word_B 1 ht).trans tau_word.symm
  have hinit : y 0 ∈ curvePeriodField := by
    have hs := hy.split hf.cont [Letter.Z] ht
    rw [h₀,htau] at hs
    rw [show y 0 = -attach h f ([Letter.Z] ++ [b]) 1 / tau from
      (eq_div_iff tau_ne).mpr (eq_neg_of_add_eq_zero_left hs.symm)]
    exact curvePeriodField.div_mem (curvePeriodField.neg_mem (hf.endpoint _)) tau_mem
  refine ⟨hy.cont,fun w => ?_⟩
  rw [hy.split hf.cont w ht]
  exact curvePeriodField.add_mem (curvePeriodField.mul_mem hinit ((one h).endpoint w))
    (hf.endpoint _)

end Transport

end OddZeta.V3.Depth
end

#lint+ docBlameThm
