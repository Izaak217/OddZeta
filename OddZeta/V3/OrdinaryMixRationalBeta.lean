module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixGammaChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRationalBeta · v3.0.0

The usual complex beta function at positive rational arguments lies in
the curve-period field by a smooth ordinary path on the explicit cover.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace BetaCover

open Real Set Cover

variable {m a b : ℕ}

/-- Express the usual complex beta function at positive rational arguments
as an integral of an explicitly regular algebraic differential. -/
theorem beta_eq (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    Complex.betaIntegral ((a:ℂ)/m) ((b:ℂ)/m) =
      (((∫ s in (0:ℝ)..1, m * s^(a-1) * (1-s)^(b-1) /
        (den m s^((m:ℝ)⁻¹))^(a+b)):ℝ):ℂ) := by
  let f := fun x : ℝ => x^((a:ℝ)/m-1) * (1-x)^((b:ℝ)/m-1)
  have he : Complex.betaIntegral ((a:ℂ)/m) ((b:ℂ)/m) =
      (((∫ x in (0:ℝ)..1, f x):ℝ):ℂ) := by
    rw [Complex.betaIntegral,← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    simp only [f,Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),Complex.ofReal_sub,
      Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]
  have hc : ContinuousOn (coord m) (uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact coord_cont m
  have hp (u : ℝ) (hu : u ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) :
      HasDerivAt (coord m) (speed m u) u ∧ 0 ≤ speed m u := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one] at hu
    have ht := sub_pos.mpr hu.2
    have hu' := hu.1
    exact ⟨deriv hm (Ioo_subset_Icc_self hu),by unfold speed; positivity⟩
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := f)
    hc (fun u hu => (hp u hu).1) (fun u hu => (hp u hu).2)
  have h₀ : coord m 0 = 0 := by simp [coord,hm.ne']
  have h₁ : coord m 1 = 1 := by simp [coord,den,hm.ne']
  rw [h₀,h₁] at h
  rw [he,← h]
  exact congrArg Complex.ofReal
    (intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun _ hs => pull hm ha hb hs))

/-- The complete beta function at arbitrary positive rational arguments
lies in the chart-defined curve-period field. -/
theorem beta_mem (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    Complex.betaIntegral ((a:ℂ)/m) ((b:ℂ)/m) ∈ curvePeriodField := by
  rw [beta_eq hm ha hb]
  have hv := RealPoly.one.sub RealPoly.param
  have hD : RealPoly (den m) := (RealPoly.param.pow m).add (hv.pow m)
  have hM : RealPoly (fun _ : ℝ => (m:ℝ)) :=
    RealPoly.const (by rw [Complex.ofReal_natCast]; exact natCast_mem _ _)
  exact radical hD ((hM.mul (RealPoly.param.pow (a-1))).mul (hv.pow (b-1)))
    (fun _ hs => den_pos m hs) hm (a+b)

/-- Rational arguments need not have equal denominators. -/
theorem beta_mem_mixed {n : ℕ} (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    Complex.betaIntegral ((a:ℂ)/m) ((b:ℂ)/n) ∈ curvePeriodField := by
  have h := beta_mem (mul_pos hm hn) (mul_pos ha hn) (mul_pos hb hm)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn.ne'),mul_comm (m:ℂ),
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hm.ne')] at h
  exact h

end BetaCover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
