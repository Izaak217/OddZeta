module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuintic
public import OddZeta.V3.LegendreRows
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # OddZeta.V3.LegendreQuinticBranch · v3.0.4

Use the already established angular primitive as a logarithm along
the real arc. Composing its derivative with the amplitude recovers
the pole differential in the original coordinate, with clearing
integer two and holomorphic correction 2(1+d).
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set

variable {m x : ℝ}

/-- A continuous complex-valued lift with a real value on the arc. -/
def branch (m x : ℝ) : ℂ := (primitive m (angle x) : ℂ)

/-- The angular extension is continuous through both endpoints. -/
theorem branch_cont (hm : m ∈ Ioo (0:ℝ) 1) : Continuous (branch m) := by
  have hp : Continuous (primitive m) := continuous_iff_continuousAt.mpr
    fun a ↦ (primitive_deriv hm a).continuousAt
  exact Complex.continuous_ofReal.comp (hp.comp (continuous_arcsin.comp continuous_sqrt))

/-- On the closed arc the lift is the ordinary real logarithm of the
normalized quotient of the two tangents. -/
theorem branch_log (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    branch m x = (Real.log (g m x / g m 0) : ℂ) := by
  rw [branch, primitive_angle hm hx, tangent_quotient hm hx]

/-- The branch is normalized at Q. -/
theorem branch_zero (hm : m ∈ Ioo (0:ℝ) 1) : branch m 0 = 0 := by
  rw [branch, primitive_angle hm (by simp)]
  simp [ratio, k]

/-- Exponentiating the difference gives the actual tangent quotient. -/
theorem branch_exp (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    Complex.exp (branch m x - branch m 0) = ((g m x / g m 0 : ℝ):ℂ) := by
  rw [branch_zero hm, sub_zero, branch_log hm hx, tangent_quotient hm hx,
    ← Complex.ofReal_exp, Real.exp_log (ratio_pos hm hx)]

/-- Algebraic modulus and endpoint supply the algebraicity condition
for the lifted differential. -/
theorem branch_exp_algebraic (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hm' : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hx' : (x:ℂ) ∈ algebraicClosure ℚ ℂ) :
    Complex.exp (branch m x - branch m 0) ∈ algebraicClosure ℚ ℂ := by
  rw [branch_exp hm hx]
  exact tangent_algebraic hm hx hm' hx'

private theorem real_branch_deriv (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive m ∘ angle)
      (2*xi m (t m) x - 2*(1+d m)*omega m x) x := by
  have hp := sqrt_pos.mpr hx.1
  have hl : √x < 1 := by simpa using sqrt_lt_sqrt hx.1.le hx.2
  have hi : angle x ∈ Ioo (0:ℝ) (π/2) :=
    ⟨arcsin_pos.mpr hp, arcsin_lt_pi_div_two.mpr hl⟩
  let r := (1/√(1-(√x)^2)) * (1/(2*√x))
  have ha : HasDerivAt angle r x :=
    (hasDerivAt_arcsin (by linarith : √x ≠ -1) hl.ne).comp x (hasDerivAt_sqrt hx.1.ne')
  have he : HasDerivAt (X ∘ angle) 1 x := by
    apply (hasDerivAt_id' x).congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
      (fun _ hy ↦ X_angle (Ioo_subset_Icc_self hy))
  have hu : X' (angle x) * r = 1 := ((X_deriv (angle x)).comp x ha).unique he
  have hd := (primitive_deriv hm (angle x)).comp x ha
  rw [← pull_third hm (t m) hi, ← pull_first hm hi, X_angle (Ioo_subset_Icc_self hx)] at hd
  have hxi : xi m (t m) x = 2*d m*third m (t m) x := by
    rw [xi, mul_div_assoc, ← A_t hm, A]
  rw [hxi]
  convert hd using 1
  linear_combination -(4*d m*third m (t m) x - 2*(1+d m)*omega m x) * hu

/-- The lift differentiates to twice the normalized third-kind differential
minus the holomorphic correction on the open oval. -/
theorem branch_deriv (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (branch m)
      (2*(xi m (t m) x : ℂ) - 2*(1+(d m:ℂ))*(omega m x:ℂ)) x := by
  have h := (real_branch_deriv hm hx).ofReal_comp
  push_cast at h
  exact h

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
