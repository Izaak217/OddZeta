module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchEndpoints
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real analytic identities for the exceptional half argument · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Set

variable {k : ℕ} {x : ℝ}

/-- A real form of the positive-index series. -/
def realLi (k : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ k

/-- The real and complex conventions agree term by term. -/
theorem realLi_coe (k : ℕ) (x : ℝ) : (realLi k x : ℂ) = li x k := by
  simp only [realLi, li, Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

/-- The zero endpoint is zero in every order. -/
theorem realLi_zero (k : ℕ) : realLi k 0 = 0 := by
  simp [realLi]

/-- The basic real logarithm series on the disk. -/
theorem realLi_one (hx : |x| < 1) : realLi 1 x = -Real.log (1 - x) := by
  simpa only [realLi, pow_one] using (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq

/-- Continuity up to and including both real endpoints follows from the p-series majorant. -/
theorem continuousOn_realLi (hk : 1 < k) : ContinuousOn (realLi k) (Icc (-1) 1) := by
  have ht : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ k) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk)
  apply continuousOn_tsum (f := fun n : ℕ => fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1) ^ k)
    (fun n => by fun_prop) ht
  intro n x hx
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)) (by positivity)

/-- At one the convergent real series gives the true Riemann zeta value. -/
theorem realLi_one_arg (hk : 1 < k) : (realLi k 1 : ℂ) = riemannZeta k := by
  have h : (1 : ℝ) < (k : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast hk
  rw [realLi_coe, Complex.ofReal_one, li, zeta_eq_tsum_one_div_nat_add_one_cpow h]
  simp only [one_pow, Complex.cpow_natCast]

/-- The real normalization at weight two. -/
theorem realLi_two_one : realLi 2 1 = Real.pi ^ 2 / 6 := by
  have he := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at he
  simpa [realLi] using he

/-- Differentiating the real power series on an arbitrary smaller interval is justified
by a geometric majorant for all derivatives of order one in the sum. -/
theorem hasDerivAt_realLi (k : ℕ) (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (realLi (k + 1)) (realLi k x / x) x := by
  obtain ⟨r, hr, hr1⟩ := exists_between hx
  have hr0 := lt_of_le_of_lt (abs_nonneg x) hr
  let f := fun (n : ℕ) (y : ℝ) => y ^ (n + 1) / ((n : ℝ) + 1) ^ (k + 1)
  let g := fun (n : ℕ) (y : ℝ) => y ^ n / ((n : ℝ) + 1) ^ k
  have hder (n : ℕ) (y : ℝ) (_ : y ∈ Ioo (-r) r) : HasDerivAt (f n) (g n y) y := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    convert ((hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ (k + 1))) using 1
    dsimp only [g]
    rw [Nat.cast_add_one, Nat.add_sub_cancel, pow_succ ((n : ℝ) + 1)]
    field_simp
  have hg (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) : ‖g n y‖ ≤ r ^ n := by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow,
      abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
    have hh : 1 ≤ ((n : ℝ) + 1) ^ k := one_le_pow₀ (by simp)
    exact (div_le_self (by positivity) hh).trans (pow_le_pow_left₀ (abs_nonneg y)
      (abs_lt.mpr hy).le n)
  have h0 : Summable (fun n => f n 0) := by simp [f]
  have H := hasDerivAt_tsum_of_isPreconnected
    (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo hder hg
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr0, hr0⟩) h0 (abs_lt.mp hr)
  have he : realLi k x / x = ∑' n, g n x := by
    rw [realLi, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    dsimp only [g]
    rw [pow_succ]
    field_simp
  rw [he]
  exact H

/-- Continuity of the logarithmic product at the removable endpoint, using the slope
of log(1−x) at zero and the continuous extension of x log x. -/
theorem continuousAt_log_product (hx : x < 1) :
    ContinuousAt (fun t : ℝ => Real.log t * Real.log (1 - t)) x := by
  let f := fun t : ℝ => Real.log (1 - t)
  have hf : DifferentiableAt ℝ f x :=
    (differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id).log (sub_pos.mpr hx).ne'
  have hd : ContinuousAt (dslope f 0) x := by
    by_cases h0 : x = 0
    · subst x
      exact continuousAt_dslope_same.mpr hf
    · exact (continuousAt_dslope_of_ne h0).mpr hf.continuousAt
  have he : (fun t : ℝ => Real.log t * Real.log (1 - t)) =
      fun t => (t * Real.log t) * dslope f 0 t := by
    funext t
    have hh := sub_smul_dslope f 0 t
    simp only [sub_zero, smul_eq_mul] at hh
    rw [mul_comm t, mul_assoc, hh]
    simp [f]
  rw [he]
  exact Real.continuous_mul_log.continuousAt.mul hd

/-- A convenient endpoint version of the mean value theorem. -/
theorem endpoint_const {f : ℝ → ℝ} (hx : 0 < x)
    (hc : ContinuousOn f (Icc 0 x))
    (hd : ∀ t ∈ Ioo 0 x, HasDerivAt f 0 t) : f x = f 0 := by
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hx hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sub_pos.mpr hx).ne')

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
