module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreCharts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreInfinity · v3.0.0

The infinity chart. Its explicit local expansions certify the
double pole of the second differential with no residue.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Chart

open Filter Topology Set

variable {m t v z u c : ℂ}


/-- Second-order pole with no residue, expressed by an analytic
remainder after subtracting the sole principal term. -/
def Double (f : ℂ → ℂ) (d : ℂ) : Prop :=
  d ≠ 0 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] 0, f z = d/z^2 + g z

/-- The abscissa of the point at infinity in a local parameter z. -/
def infinityX (z : ℂ) : ℂ := 1/z^2

/-- Derivative of the abscissa. -/
def infinityDX (z : ℂ) : ℂ := -2/z^3

/-- The ordinate on the infinity chart, with w the chosen analytic unit. -/
def infinityY (w : ℂ → ℂ) (z : ℂ) : ℂ := w z/z^3

/-- The abscissa has the displayed derivative on the punctured chart. -/
theorem infinity_deriv (hz : z ≠ 0) : HasDerivAt infinityX (infinityDX z) z := by
  unfold infinityX infinityDX
  convert (hasDerivAt_const z (1:ℂ)).div ((hasDerivAt_id' z).pow 2) (pow_ne_zero _ hz) using 1
  norm_num
  field_simp

/-- In the infinity chart w² = (z²−1)(z²−m). -/
theorem infinity_equation {w : ℂ → ℂ} (hw : w z ^ 2 = (z^2-1)*(z^2-m)) (hz : z ≠ 0) :
    infinityY w z ^ 2 = cubic m (infinityX z) := by
  rw [infinityY,div_pow,hw,cubic,infinityX]
  field_simp

/-- Coefficient of the first form in the infinity chart. -/
theorem infinity_first {w : ℂ → ℂ} (hz : z ≠ 0) :
    infinityDX z * (1/(2*infinityY w z)) = -1 / w z := by
  by_cases hw : w z = 0
  · simp [infinityY,hw]
  rw [infinityDX,infinityY]
  field_simp

/-- Coefficient of the second form decomposed into the entire principal
part and a regular expression. -/
theorem infinity_second {w : ℂ → ℂ} (hw : w z ^ 2 = (z^2-1)*(z^2-m))
    (h₀ : w 0 ^ 2 = m) (hn : w 0 ≠ 0) (hu : w z ≠ 0)
    (hs : w z + w 0 ≠ 0) (hz : z ≠ 0) :
    infinityDX z * ((1-m*infinityX z)*(1/(2*infinityY w z))) =
      (m/w 0)/z^2 + (-1/w z - m*(z^2-1-m)/(w z*w 0*(w z+w 0))) := by
  rw [mul_left_comm, infinity_first hz,infinityX]
  have hv : (w z-w 0)*(w z+w 0) = z^2*(z^2-1-m) := by
    rw [mul_comm,← sq_sub_sq,hw,h₀]
    ring
  have he : z^2-1-m = ((w z-w 0)*(w z+w 0))/z^2 := by
    rw [hv,mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
  rw [he]
  field_simp
  ring

/-- The extra denominator in the third form supplies a double zero
at infinity. -/
theorem infinity_third {w : ℂ → ℂ} (hz : z ≠ 0)
    (v : ℂ) :
    infinityDX z * coeff m t v (infinityX z) (infinityY w z) =
      (2*v/t)*((-1/w z)*(z^2/(z^2-m*t))) := by
  have He : 1-m*t*infinityX z = (z^2-m*t)/z^2 := by
    rw [infinityX]
    field_simp
  rw [coeff,He,div_div_eq_mul_div,← infinity_first (w := w) hz]
  ring

/-- The first and normalized third forms are regular at infinity.
The second has only a double pole, with zero residue. -/
theorem infinity (hm : m ≠ 0) (ht : t ≠ 0) (v : ℂ) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧
      (∀ z ≠ 0, infinityY w z ^ 2 = cubic m (infinityX z)) ∧
      Regular (fun z => infinityDX z * (1/(2*infinityY w z))) ∧
      Double (fun z => infinityDX z * ((1-m*infinityX z)*(1/(2*infinityY w z)))) (m/w 0) ∧
      Regular (fun z => infinityDX z * coeff m t v (infinityX z) (infinityY w z)) := by
  obtain ⟨w,ha,hw,hs⟩ := exists_branch
    (show AnalyticAt ℂ (fun z : ℂ => (z^2-1)*(z^2-m)) 0 by fun_prop)
    (by simpa using hm)
  have h₀ : w 0 ^ 2 = m := by simpa using hs 0
  have hu : w 0 + w 0 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hw
  have hd : (0:ℂ)^2-m*t ≠ 0 := by simpa using mul_ne_zero hm ht
  have hf : AnalyticAt ℂ (fun z => -1/w z) 0 := analyticAt_const.div ha hw
  refine ⟨w,ha,hw,fun z hz => infinity_equation (hs z) hz,⟨_,hf,?_⟩,
    ⟨div_ne_zero hm hw,fun z => -1/w z - m*(z^2-1-m)/(w z*w 0*(w z+w 0)),?_,?_⟩,
    ⟨fun z => (2*v/t)*((-1/w z)*(z^2/(z^2-m*t))),?_,?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact infinity_first hz
  · exact hf.sub ((show AnalyticAt ℂ (fun z : ℂ => m*(z^2-1-m)) 0 by fun_prop).div
      ((ha.mul analyticAt_const).mul (ha.add analyticAt_const))
      (mul_ne_zero (mul_ne_zero hw hw) hu))
  · filter_upwards [self_mem_nhdsWithin,
      (ha.continuousAt.eventually_ne hw).filter_mono nhdsWithin_le_nhds,
      ((ha.add analyticAt_const).continuousAt.eventually_ne hu).filter_mono nhdsWithin_le_nhds]
      with z hz hn hp
    exact infinity_second (hs z) h₀ hw hn hp hz
  · exact analyticAt_const.mul (hf.mul ((analyticAt_id.pow 2).div
      ((analyticAt_id.pow 2).sub analyticAt_const) hd))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact infinity_third hz v


end OddZeta.V3.Legendre.Forms.Chart

#lint+ docBlameThm
