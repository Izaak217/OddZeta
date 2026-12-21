module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerPath
public import OddZeta.V3.BetaEulerGeometric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSmooth · v3.0.0

A smooth divided difference removes the entire elementary pole
part before any reversal of integration or endpoint evaluation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Nonvanishing denominator of the smooth part. -/
def denom (q : ℕ) (x t : ℝ) : ℂ := (Y q x:ℂ)*((Y q x:ℂ)+Y q t)

/-- The smooth part after removing the elementary pole. -/
def smooth (k : Slot q) (x t : ℝ) : ℂ :=
  geo q (root k*t) x / denom q x t

/-- Its derivative in the second variable on the closed rectangle. -/
def mixed (k : Slot q) (x t : ℝ) : ℂ :=
  (root k * left q (root k*t) x * denom q x t -
    geo q (root k*t) x * ((Y q x:ℂ)*rate q t)) / denom q x t ^ 2

/-- The smooth path correction, including on the axis t=0. -/
def remainder (k : Slot q) (s t : ℝ) : ℂ := ∫ x in 0..s, smooth k x t

/-- No denominator vanishes even at the corner (0,0). -/
theorem denom_ne (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    denom q x t ≠ 0 := by
  have hx' := Y_pos hq hx
  have ht' := Y_pos hq ht
  rw [denom,← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_ne_zero]
  positivity

/-- Derivative of the denominator. -/
theorem denom_deriv (hq : 0 < q) (x : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (denom q x) ((Y q x:ℂ)*rate q t) t :=
  ((Y_deriv hq ht).ofReal_comp.const_add (Y q x:ℂ)).const_mul _

/-- The smooth quotient has a derivative all the way to the second axis. -/
theorem smooth_deriv (k : Slot q) (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (smooth k x) (mixed k x t) t := by
  have hd : HasDerivAt (fun a : ℝ => root k * a) (root k) t := by
    simpa using! (hasDerivAt_id' t).ofReal_comp.const_mul (root k)
  have he := (left_deriv q (root k*t) x).scomp t hd
  simp only [smul_eq_mul] at he
  exact he.fun_div (denom_deriv (level_pos k) x ht) (denom_ne (level_pos k) hx ht)

/-- The geometric polynomial is jointly continuous. -/
theorem geo_cont (q : ℕ) : Continuous (Function.uncurry (geo q)) := by
  unfold Function.uncurry geo
  fun_prop

/-- Its first partial is jointly continuous. -/
theorem left_cont (q : ℕ) : Continuous (Function.uncurry (left q)) := by
  unfold Function.uncurry left
  fun_prop

/-- Continuity at every point of the closed rectangles under consideration. -/
theorem mixed_cont (k : Slot q) (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    ContinuousAt (Function.uncurry (mixed k)) (x,t) := by
  have h : Continuous (fun p : ℝ × ℝ => (root k*p.2,(p.1:ℂ))) := by fun_prop
  have h₁ := ((geo_cont q).comp h).continuousAt (x := (x,t))
  have h₂ := ((left_cont q).comp h).continuousAt (x := (x,t))
  have h₃ : Continuous (Function.uncurry (denom q)) := by
    unfold Function.uncurry denom Y
    fun_prop
  have h₄ : ContinuousAt (fun p : ℝ × ℝ => rate q p.2) (x,t) := by
    have ht' := Y_pos (level_pos k) ht
    unfold rate
    exact ContinuousAt.div (by fun_prop) (continuousAt_const.mul ((Y_cont q).comp
      continuous_snd).continuousAt) (mul_ne_zero two_ne_zero ht'.ne')
  exact (((continuousAt_const.mul h₂).mul h₃.continuousAt).sub
    (h₁.mul ((Complex.continuous_ofReal.comp ((Y_cont q).comp continuous_fst)).continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp h₄)))).div
      (h₃.continuousAt.pow 2) (pow_ne_zero _ (denom_ne (level_pos k) hx ht))

/-- Continuity in the integration coordinate at every parameter, including zero. -/
theorem smooth_integrable (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    IntervalIntegrable (fun x => smooth k x t) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  have h := (geo_cont q).comp
    (show Continuous (fun x : ℝ => (root k*t,(x:ℂ))) by fun_prop)
  have hd : Continuous (fun x => denom q x t) := by unfold denom Y; fun_prop
  exact h.continuousOn.div hd.continuousOn
    (fun _ hx => denom_ne (level_pos k) (interior hs hx) ht)


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
