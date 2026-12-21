module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuarterData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuarterFirst · v3.0.3

The decreasing involution of the positive arc preserves the unsigned
first-kind integral. Its fixed point therefore gives exactly half the
complete first integral.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set MeasureTheory

variable {m x : ℝ}

/-- Möbius substitution interchanging the two endpoints. -/
def mirror (m x : ℝ) : ℝ := (1-x)/(1-m*x)

/-- The substitution is regular through both endpoints. -/
theorem mirror_deriv (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ≤ 1) :
    HasDerivAt (mirror m) ((m-1)/(1-m*x)^2) x := by
  have hp := one_sub_pos hm hx
  unfold mirror
  convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).fun_div
    ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul m)) hp.ne' using 1
  simp only [Pi.sub_apply]
  ring

/-- The quarter-period argument is the interior fixed point. -/
theorem mirror_t (hm : m ∈ Ioo (0:ℝ) 1) : mirror m (t m) = t m := by
  have hd := d_pos hm
  rw [mirror, mt hm, show 1-(1-d m) = d m by ring, div_eq_iff hd.ne', t]
  field_simp
  ring

/-- The ordinate multiplier is positive on the open arc. -/
theorem mirror_y (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    y m (mirror m x) = (1-m) * y m x / (1-m*x)^2 := by
  have hp := one_sub_pos hm hx.2.le
  have hm' := sub_pos.mpr hm.2
  have hy := y_pos hm hx
  have hsq : y m x ^ 2 = x*(1-x)*(1-m*x) :=
    sq_sqrt (mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) hp).le
  have h₁ : 1-mirror m x = x*(1-m)/(1-m*x) := by
    rw [mirror, sub_div' hp.ne']
    congr 1
    ring
  have h₂ : 1-m*mirror m x = (1-m)/(1-m*x) := by
    unfold mirror
    field_simp
    ring
  change √(mirror m x * (1-mirror m x) * (1-m*mirror m x)) = _
  rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, div_pow, mul_pow, hsq, h₁, h₂,
    mirror]
  field_simp

/-- Pullback of the first differential reverses orientation. -/
theorem mirror_pull (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    ((m-1)/(1-m*x)^2) • (omega m ∘ mirror m) x = -omega m x := by
  have hp := one_sub_pos hm hx.2.le
  have hm' := sub_pos.mpr hm.2
  have hy := y_pos hm hx
  rw [smul_eq_mul, Function.comp_apply, omega, mirror_y hm hx, omega,
    show m-1 = -(1-m) by ring]
  field_simp

/-- Integration on the first subarc maps to the second subarc with
opposite orientation. There is no smoothness assumption on the original
integrand at the branch points. -/
theorem mirror_integral (hm : m ∈ Ioo (0:ℝ) 1) :
    (∫ x in 1..t m, omega m x) = -(∫ x in (0:ℝ)..t m, omega m x) := by
  have ht := t_mem hm
  have hc : ContinuousOn (mirror m) (uIcc 0 (t m)) := by
    rw [uIcc_of_le ht.1.le]
    exact fun x hx =>
      (mirror_deriv hm (hx.2.trans ht.2.le)).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo (min 0 (t m)) (max 0 (t m)),
      HasDerivAt (mirror m) ((m-1)/(1-m*x)^2) x := by
    rw [min_eq_left ht.1.le, max_eq_right ht.1.le]
    exact fun _ hx => mirror_deriv hm (hx.2.trans ht.2).le
  have hn : ∀ x ∈ Ioo (min 0 (t m)) (max 0 (t m)), (m-1)/(1-m*x)^2 ≤ 0 :=
    fun _ _ => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm.2.le) (sq_nonneg _)
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (g := omega m) (f' := fun x => (m-1)/(1-m*x)^2) hc hd hn
  rw [mirror_t hm, show mirror m 0 = 1 by simp [mirror]] at h
  rw [← h, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le ht.1.le]
  exact fun _ hx => mirror_pull hm ⟨hx.1, hx.2.trans ht.2⟩

/-- Exact quarter-period identity for the first integral. -/
theorem F_t (hm : m ∈ Ioo (0:ℝ) 1) : F m (t m) = K m / 2 := by
  have h₁ := (F_eq hm (t_closed hm)).1
  have h₂ := (F_eq hm (show (1:ℝ) ∈ Icc 0 1 by simp)).1
  have he := mirror_integral hm
  rw [intervalIntegral.integral_symm (t m) 1] at he
  unfold K F
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ (h₁.symm.trans h₂)]
  linarith only [he]

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
