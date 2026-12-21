module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSquareChart
public import OddZeta.V3.BetaEulerFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixBetaChart · v3.0.0

The real superelliptic Euler paths after the endpoint substitution.
The positive radicand is a geometric polynomial, including at one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace BetaChart

open Real Set Cover Beta Beta.Euler

variable {q : ℕ} {r t s : ℝ}

/-- A quadratic endpoint change that removes the branch singularity at one. -/
def arg (r t : ℝ) : ℝ := 1-(1-r*t)^2

/-- The positive speed in the interior, possibly zero on a constant path. -/
def speed (r t : ℝ) : ℝ := 2*r*(1-r*t)

/-- A polynomial with constant term one after pulling back the branch equation. -/
def geo (q : ℕ) (r t : ℝ) : ℝ := ∑ j ∈ range q, arg r t ^ j

/-- Inverse endpoint in the new coordinate. -/
def endpoint (s : ℝ) : ℝ := 1-√(1-s)

/-- The endpoint map is valid on the entire closed interval. -/
theorem endpoint_spec (hs : s ∈ Icc (0:ℝ) 1) :
    endpoint s ∈ Icc (0:ℝ) 1 ∧ arg (endpoint s) 1 = s := by
  have h := sub_nonneg.mpr hs.2
  have h' : √(1-s) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith [hs.1]⟩
  exact ⟨⟨sub_nonneg.mpr h',sub_le_self _ (sqrt_nonneg _)⟩,
    by rw [arg,endpoint,mul_one,sub_sub_cancel,sq_sqrt h,sub_sub_cancel]⟩

/-- An algebraic path endpoint stays algebraic. -/
theorem endpoint_alg (hs : s ∈ Icc (0:ℝ) 1) (ha : (s:ℂ) ∈ AlgNumbers) :
    (endpoint s:ℂ) ∈ AlgNumbers := by
  rw [endpoint,Complex.ofReal_sub,Complex.ofReal_one]
  exact AlgNumbers.sub_mem AlgNumbers.one_mem
    (SquareChart.sqrt_alg (sub_nonneg.mpr hs.2) (by
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      exact AlgNumbers.sub_mem AlgNumbers.one_mem ha))

/-- The pulled-back coordinate is a polynomial with algebraic coefficients. -/
theorem arg_poly (hr : (r:ℂ) ∈ AlgNumbers) : RealPoly (arg r) :=
  RealPoly.one.sub ((RealPoly.one.sub ((RealPoly.const hr).mul RealPoly.param)).pow 2)

/-- The geometric factor of the radicand is a polynomial. -/
theorem geo_poly (hr : (r:ℂ) ∈ AlgNumbers) (q : ℕ) : RealPoly (geo q r) :=
  RealPoly.sum (range q) (F := fun j t => arg r t ^ j) (fun j => (arg_poly hr).pow j)

/-- The segment remains on the positive real sheet. -/
theorem arg_nonneg (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ arg r t := by
  have hl := mul_nonneg hr.1 ht.1
  have hu : r*t ≤ 1 := (mul_le_of_le_one_left ht.1 hr.2).trans ht.2
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl))

/-- Positivity even at the original branch point. -/
theorem geo_pos (hq : 0 < q) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < geo q r t := by
  exact sum_pos' (fun _ _ => pow_nonneg (arg_nonneg hr ht) _)
    ⟨0,mem_range.mpr hq,by simp⟩

/-- Derivative of the endpoint substitution. -/
theorem arg_deriv (r t : ℝ) : HasDerivAt (arg r) (speed r t) t := by
  unfold arg speed
  have h := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).const_mul r)).pow 2
  convert (hasDerivAt_const t (1:ℝ)).sub h using 1
  norm_num
  ring

/-- The speed has the sign required for substitution. -/
theorem speed_nonneg (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ speed r t := by
  have h : r*t < 1 := (mul_le_of_le_one_left ht.1.le hr.2).trans_lt ht.2
  exact mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr h.le)

/-- The branch variable itself, with the endpoint zero canceled only
after the open interval is specified. -/
theorem pull_Y (hq : 0 < q) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    Y q (arg r t) = (1-r*t)*√(geo q r t) := by
  have h : 0 < 1-r*t := sub_pos.mpr ((mul_le_of_le_one_left ht.1.le hr.2).trans_lt ht.2)
  have hg := geo_pos hq hr (Ioo_subset_Icc_self ht)
  have he : 1-arg r t^q = geo q r t * (1-arg r t) := (geom_sum_mul_neg _ _).symm
  rw [Y,he,show 1-arg r t = (1-r*t)^2 by rw [arg,sub_sub_cancel],
    sqrt_mul hg.le,sqrt_sq h.le,mul_comm]

end BetaChart

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
