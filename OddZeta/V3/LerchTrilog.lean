module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDilog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The marked cubic at one half · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Set

variable {x : ℝ}

/-- Doubling on the closed real interval follows by continuous extension of the
two-root distribution formula. -/
theorem realLi_three_distribution (hx : x ∈ Icc (0 : ℝ) 1) :
    realLi 3 (x ^ 2) = 4 * (realLi 3 x + realLi 3 (-x)) := by
  have hk : 1 < (3 : ℕ) := by norm_num
  have he : EqOn (fun t => realLi 3 (t ^ 2))
      (fun t => 4 * (realLi 3 t + realLi 3 (-t))) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have htc : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    have hd := li_distribution 2 htc (show 0 < 3 by norm_num)
    rw [sum_signs] at hd
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul, Complex.ofReal_add, realLi_coe, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    norm_num only [Nat.cast_ofNat, AddChar.map_zero_eq_one, phase_two, mul_one, mul_neg,
      show 3 - 1 = (2 : ℕ) by rfl, show (2 : ℂ) ^ 2 = 4 by norm_num] at hd
    exact hd
  have h1 : ContinuousOn (fun t => realLi 3 (t ^ 2)) (Icc (0 : ℝ) 1) := by
    apply continuousOn_realLi_comp (g := fun t => t ^ 2) hk (continuousOn_id.pow 2)
    intro t ht
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ ht.1 ht.2
  have h2 : ContinuousOn (fun t => 4 * (realLi 3 t + realLi 3 (-t))) (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (((continuousOn_realLi hk).mono ?_).add
      (continuousOn_realLi_comp (g := fun t => -t) hk continuousOn_id.neg ?_))
    · exact fun _ ht => ⟨by linarith [ht.1], ht.2⟩
    · intro t ht
      rw [abs_neg, abs_of_nonneg ht.1]
      exact ht.2
  exact he.of_subset_closure h1 h2 Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]) hx

/-- The alternating endpoint, with the sign from positive powers starting at one. -/
theorem realLi_three_neg_one : realLi 3 (-1) = -(3 / 4) * realLi 3 1 := by
  have he := realLi_three_distribution (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  rw [one_pow] at he
  linarith

/-- The three-argument identity whose midpoint gives the exceptional cubic. -/
def cubicSum (t : ℝ) : ℝ :=
  realLi 3 t + realLi 3 (1 - t) + realLi 3 (fraction t) -
    (Real.pi ^ 2 / 6) * Real.log (1 - t) +
    (Real.log t * Real.log (1 - t)) * Real.log (1 - t) / 2 -
    Real.log (1 - t) ^ 3 / 6

/-- Endpoint continuity includes both the logarithmic product at zero and the
alternating series at the right endpoint. -/
theorem continuousOn_cubicSum : ContinuousOn cubicSum (Icc 0 (1 / 2)) := by
  have hk : 1 < (3 : ℕ) := by norm_num
  have h1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc (-1 : ℝ) 1 :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ContinuousOn (fun t => realLi 3 (1 - t)) (Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_realLi_comp (g := fun t => 1 - t) hk (continuousOn_const.sub continuousOn_id)
      (fun _ ht => abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have h3 := continuousOn_realLi_comp hk (continuousOn_fraction le_rfl)
    (fun _ ht => fraction_abs_le ht.1 ht.2)
  have hl : ContinuousOn (fun t => Real.log (1 - t)) (Icc (0 : ℝ) (1 / 2)) :=
    (continuousOn_const.sub continuousOn_id).log (fun t ht =>
      (show 0 < 1 - t by linarith [ht.2]).ne')
  have hlp : ContinuousOn (fun t => Real.log t * Real.log (1 - t)) (Icc (0 : ℝ) (1 / 2)) :=
    fun _ ht => (continuousAt_log_product (by linarith [ht.2])).continuousWithinAt
  exact ((((((continuousOn_realLi hk).mono h1).add h2).add h3).sub
    (continuousOn_const.mul hl)).add ((hlp.mul hl).div_const 2)).sub ((hl.pow 3).div_const 6)

/-- Differentiating the cubic identity reduces exactly to the two dilogarithm identities. -/
theorem cubicSum_deriv (t : ℝ) (ht : t ∈ Ioo 0 (1 / 2)) : HasDerivAt cubicSum 0 t := by
  have ht0 := ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  have hs := sub_pos.mpr ht1
  have h1 := hasDerivAt_realLi 2 (show |t| < 1 by rwa [abs_of_pos ht0]) ht0.ne'
  have h2 := hasDerivAt_realLi 2
    (show |1 - t| < 1 by rw [abs_of_pos hs]; linarith) hs.ne'
  have h3 := hasDerivAt_realLi 2 (fraction_abs ht0 ht.2)
    (div_ne_zero (neg_ne_zero.mpr ht0.ne') hs.ne')
  have hd := (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hl := hd.log hs.ne'
  have hlp := (Real.hasDerivAt_log ht0.ne').mul hl
  have he2 : realLi 2 (1 - t) =
      Real.pi ^ 2 / 6 - Real.log t * Real.log (1 - t) - realLi 2 t := by
    linarith [realLi_two_reflection ht0 ht1]
  have he3 : realLi 2 (fraction t) = -realLi 2 t - Real.log (1 - t) ^ 2 / 2 := by
    linarith [realLi_two_fraction ht0 ht.2.le]
  convert ((((h1.add (h2.comp t hd)).add (h3.comp t (fraction_deriv hs))).sub
    (hl.const_mul (Real.pi ^ 2 / 6))).add ((hlp.mul hl).div_const 2)).sub
      ((hl.pow 3).div_const 6) using 1
  · rfl
  simp only [Pi.mul_apply, he2, he3]
  rw [fraction]
  field_simp
  ring

/-- The midpoint identity retains the coefficient 7/8 of the zeta value. -/
theorem realLi_three_half :
    realLi 3 (1 / 2) = 7 / 8 * realLi 3 1 - Real.pi ^ 2 / 12 * Real.log 2 +
      Real.log 2 ^ 3 / 6 := by
  have he := endpoint_const (by norm_num : (0 : ℝ) < 1 / 2) continuousOn_cubicSum cubicSum_deriv
  have hd : fraction (1 / 2) = -1 := by norm_num [fraction]
  have hz : fraction 0 = 0 := by simp [fraction]
  unfold cubicSum at he
  rw [hd, hz, realLi_three_neg_one, realLi_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    sub_zero, Real.log_zero, Real.log_one, one_div, Real.log_inv] at he
  rw [one_div]
  linarith

/-- Complete Lerch (2), the exceptional whole-shift cubic for damping 1/2. -/
theorem dirichlet_two_three :
    dirichlet (1 : DirichletCharacter ℂ 1) 2 3 1 =
      (7 / 4 : ℂ) * riemannZeta 3 - (Real.pi : ℂ) ^ 2 / 6 * Real.log 2 +
        (Real.log 2 : ℂ) ^ 3 / 3 := by
  rw [dirichlet_eq_realLi (by norm_num), Nat.cast_ofNat, Nat.cast_ofNat, ← one_div,
    realLi_three_half]
  push_cast
  rw [realLi_one_arg (by norm_num : 1 < (3 : ℕ)), Nat.cast_ofNat]
  ring

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
