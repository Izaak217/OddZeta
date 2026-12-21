module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRealSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dilogarithm transformations and the excluded square · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Set

variable {x : ℝ}

/-- Continuity in a real parameter, including a possible endpoint ±1. -/
theorem continuousOn_realLi_comp {g : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    (hk : 1 < k) (hg : ContinuousOn g s) (hr : ∀ t ∈ s, |g t| ≤ 1) :
    ContinuousOn (fun t => realLi k (g t)) s :=
  (continuousOn_realLi hk).comp hg (fun t ht => abs_le.mp (hr t ht))

/-- Derivative of the real dilogarithm away from the origin. -/
theorem deriv_two (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (realLi 2) (-Real.log (1 - x) / x) x := by
  rw [← realLi_one hx]
  exact hasDerivAt_realLi 1 hx hx0

/-- Euler reflection including the endpoint constant from the positive-index zeta sum. -/
theorem realLi_two_reflection (hx : 0 < x) (hx1 : x < 1) :
    realLi 2 x + realLi 2 (1 - x) + Real.log x * Real.log (1 - x) = Real.pi ^ 2 / 6 := by
  let f := fun t => realLi 2 t + realLi 2 (1 - t) + Real.log t * Real.log (1 - t)
  have hc : ContinuousOn f (Icc 0 x) := by
    refine ((continuousOn_realLi (show 1 < (2 : ℕ) by norm_num) |>.mono ?_).add
      (continuousOn_realLi_comp (g := fun t => 1 - t) (by norm_num) (continuousOn_const.sub continuousOn_id) ?_)).add ?_
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact fun t ht => (continuousAt_log_product (ht.2.trans_lt hx1)).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt f 0 t := by
    have ht0 := ht.1
    have ht1 := ht.2.trans hx1
    have hs := sub_pos.mpr ht1
    have hd1 := (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h1 := deriv_two (show |t| < 1 by rwa [abs_of_pos ht0]) ht0.ne'
    have h2 := deriv_two (show |1 - t| < 1 by rw [abs_of_pos hs]; linarith) hs.ne'
    rw [sub_sub_cancel] at h2
    convert (h1.add (h2.comp t hd1)).add
      ((Real.hasDerivAt_log ht0.ne').mul (hd1.log hs.ne')) using 1
    · rfl
    field_simp
    ring
  simpa only [f, realLi_zero, sub_zero, Real.log_zero, zero_mul, zero_add, add_zero,
    realLi_two_one] using endpoint_const hx hc hd

/-- Specialization at the midpoint. -/
theorem realLi_two_half :
    2 * realLi 2 (1 / 2) = Real.pi ^ 2 / 6 - Real.log 2 ^ 2 := by
  have he := realLi_two_reflection (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv] at he
  rw [one_div]
  nlinarith

/-- The ordinary whole-shift value is p times the polylogarithm at 1/p. -/
theorem dirichlet_eq_realLi {p : ℕ} (hp : 1 < p) (k : ℕ) :
    dirichlet (1 : DirichletCharacter ℂ 1) p k 1 = (p : ℂ) * realLi k (p : ℝ)⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [dirichlet_one, realLi_coe, Complex.ofReal_inv, Complex.ofReal_natCast, li_eq_mul_phi,
    mul_inv_cancel_left₀ hp0]

/-- Complete Lerch (2), the exceptional whole-shift value of order two. -/
theorem dirichlet_two_two :
    dirichlet (1 : DirichletCharacter ℂ 1) 2 2 1 =
      ((Real.pi ^ 2 / 6 - Real.log 2 ^ 2 : ℝ) : ℂ) := by
  rw [dirichlet_eq_realLi (by norm_num), ← realLi_two_half, Complex.ofReal_mul,
    one_div, Nat.cast_ofNat, Nat.cast_ofNat, Complex.ofReal_ofNat]

/-- The change of argument in the second dilogarithm identity. -/
def fraction (t : ℝ) : ℝ := -t / (1 - t)

/-- The image lies inside the open disk at each interior point of the half interval. -/
theorem fraction_abs (hx : 0 < x) (hx1 : x < 1 / 2) : |fraction x| < 1 := by
  have h1 : 0 < 1 - x := by linarith
  rw [fraction, abs_div, abs_neg, abs_of_pos hx, abs_of_pos h1, div_lt_one h1]
  linarith

/-- On the closed half interval the image can reach -1. -/
theorem fraction_abs_le (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : |fraction x| ≤ 1 := by
  have h1 : 0 < 1 - x := by linarith
  rw [fraction, abs_div, abs_neg, abs_of_nonneg hx, abs_of_pos h1, div_le_one h1]
  linarith

/-- Continuous on every half interval used for the endpoint argument. -/
theorem continuousOn_fraction (hx : x ≤ 1 / 2) : ContinuousOn fraction (Icc 0 x) := by
  exact continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id)
    (fun t ht => (show 0 < 1 - t by linarith [ht.2]).ne')

/-- The argument transformation has a rational derivative. -/
theorem fraction_deriv (hx : 0 < 1 - x) :
    HasDerivAt fraction (-1 / (1 - x) ^ 2) x := by
  convert (hasDerivAt_id' x).neg.div ((hasDerivAt_id' x).const_sub 1) hx.ne' using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

/-- Landen's identity with endpoint -1 included by continuity. -/
theorem realLi_two_fraction (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    realLi 2 x + realLi 2 (fraction x) + Real.log (1 - x) ^ 2 / 2 = 0 := by
  let f := fun t => realLi 2 t + realLi 2 (fraction t) + Real.log (1 - t) ^ 2 / 2
  have hc : ContinuousOn f (Icc 0 x) := by
    have h1 : Icc 0 x ⊆ Icc (-1 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := continuousOn_realLi_comp (show 1 < (2 : ℕ) by norm_num)
      (continuousOn_fraction hx1) (fun _ ht => fraction_abs_le ht.1 (ht.2.trans hx1))
    have hl : ContinuousOn (fun t => Real.log (1 - t)) (Icc 0 x) :=
      (continuousOn_const.sub continuousOn_id).log (fun t ht =>
        (show 0 < 1 - t by linarith [ht.2]).ne')
    exact (((continuousOn_realLi (show 1 < (2 : ℕ) by norm_num)).mono h1).add h2).add
      ((hl.pow 2).div_const 2)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt f 0 t := by
    have ht0 := ht.1
    have ht1 := ht.2.trans_le hx1
    have hs : 0 < 1 - t := by linarith
    have h1 := deriv_two (show |t| < 1 by rw [abs_of_pos ht0]; linarith) ht0.ne'
    have h2 := deriv_two (fraction_abs ht0 ht1) (div_ne_zero (neg_ne_zero.mpr ht0.ne') hs.ne')
    have he : 1 - fraction t = (1 - t)⁻¹ := by
      rw [fraction]
      field_simp
      ring
    rw [he, Real.log_inv, neg_neg] at h2
    have hd1 := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log hs.ne'
    convert (h1.add (h2.comp t (fraction_deriv hs))).add
      ((hd1.pow 2).div_const 2) using 1
    · rfl
    rw [fraction]
    field_simp
    ring
  have he := endpoint_const hx hc hd
  simpa [f, show fraction 0 = 0 by simp [fraction], realLi_zero] using he

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
