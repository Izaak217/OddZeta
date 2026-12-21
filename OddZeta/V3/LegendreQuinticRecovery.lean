module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuarterLog
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuinticRecovery · v3.0.4

Recover the endpoint by one quadratic equation over the radical field
from the positive tangent quotient of Example 8.5.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set

local notation "R" => solvableByRad ℚ ℂ

variable {m s a : ℝ}

/-- Normalization at the initial point of the positive real arc. -/
theorem tangent_quotient (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    g m s / g m 0 = ratio m s := by
  have hz : -g m 0 = 1 := by
    rw [neg_g hm (by simp)]
    simp [ratio, k]
  rw [show g m 0 = -1 by linarith, div_neg, div_one, neg_g hm hs]

/-- Recover the signed coordinate from the positive argument. -/
theorem k_of_ratio (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    k m s = (1-ratio m s) / (1+ratio m s) := by
  have hp := (angular_pos hm (angle s)).2
  rw [angular_angle hm hs] at hp
  have hr := ratio_pos hm hs
  rw [eq_div_iff (by linarith : 1+ratio m s ≠ 0), ratio]
  field_simp
  ring

/-- The cleared square relation on the full arc. -/
theorem k_sq_mul (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    k m s ^ 2 * (1-m*s) = (1-d m)^2*s*(1-s) := by
  have hp := one_sub_pos hm hs.2
  have hn := div_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) hp.le
  rw [k, mul_pow, sq_sqrt hn, mul_assoc, div_mul_cancel₀ _ hp.ne', ← mul_assoc]

/-- The inverse problem is monic quadratic even when the coordinate vanishes. -/
theorem endpoint_quadratic (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    let z := (k m s / (1-d m)) ^ 2
    s^2 - (1+m*z)*s + z = 0 := by
  have hd := sub_pos.mpr (d_lt hm)
  dsimp only
  rw [div_pow]
  field_simp
  linear_combination k_sq_mul hm hs

private theorem two_rad : (2:ℂ) ∈ R := by
  simp

/-- Closure under roots of monic quadratics by completing the square. -/
theorem rad_quadratic {x b c : ℂ} (hb : b ∈ R) (hc : c ∈ R)
    (he : x^2 - b*x + c = 0) : x ∈ R := by
  have h : 2*x-b ∈ R := by
    apply solvableByRad.rad_mem (n := 2) (by decide)
    rw [show (2*x-b)^2 = b^2 - (2:ℂ)^2*c by linear_combination 4 * he]
    exact sub_mem (pow_mem hb _) (mul_mem (pow_mem two_rad _) hc)
  rw [show x = (2*x-b+b)/2 by ring]
  exact div_mem (add_mem h hb) two_rad

/-- A radical tangent quotient at a radical modulus forces a radical endpoint. -/
theorem endpoint_rad_of_tangent (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hmr : (m:ℂ) ∈ R) (hu : ((g m s / g m 0 : ℝ):ℂ) ∈ R) : (s:ℂ) ∈ R := by
  rw [tangent_quotient hm hs] at hu
  have hd : (d m:ℂ) ∈ R := by
    apply solvableByRad.rad_mem (n := 2) (by decide)
    rw [← Complex.ofReal_pow, d_sq hm, Complex.ofReal_sub, Complex.ofReal_one]
    exact sub_mem (one_mem _) hmr
  have hk : (k m s:ℂ) ∈ R := by
    rw [k_of_ratio hm hs, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    exact div_mem (sub_mem (one_mem _) hu) (add_mem (one_mem _) hu)
  have hz := pow_mem (div_mem hk (sub_mem (one_mem _) hd)) 2
  apply rad_quadratic (add_mem (one_mem _) (mul_mem hmr hz)) hz
  exact_mod_cast endpoint_quadratic hm hs

/-- Membership of any nonzero integral power suffices for radical membership. -/
theorem rad_of_zpow {x : ℂ} {n : ℤ} (hn : n ≠ 0) (hx : x^n ∈ R) : x ∈ R := by
  cases n with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hx
    exact solvableByRad.rad_mem (by simpa using hn) hx
  | negSucc j =>
    rw [zpow_negSucc] at hx
    have h := inv_mem hx
    rw [inv_inv] at h
    exact solvableByRad.rad_mem (Nat.succ_ne_zero j) h

/-- The endpoint of Example 8.5 lies strictly inside the real arc. -/
theorem quintic_endpoint (ha : 1 < a) : 1 / (2*a) ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < a := by linarith
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- At the indicated endpoint, exclusion of the parameter from the radical
field rules out every nonzero integral power of the normalized quotient. -/
theorem quintic_tangent_exclusion (ha : 1 < a) (har : (a:ℂ) ∉ R)
    {n : ℤ} (hn : n ≠ 0) :
    ((g (1/3) (1/(2*a)) / g (1/3) 0 : ℝ):ℂ)^n ∉ R := by
  intro h
  have hm : (1/3:ℝ) ∈ Ioo 0 1 := by norm_num
  have hs := quintic_endpoint ha
  have hmr : ((1/3:ℝ):ℂ) ∈ R := by
    push_cast
    exact div_mem (one_mem _) (by simp)
  have hr := endpoint_rad_of_tangent hm (Ioo_subset_Icc_self hs) hmr (rad_of_zpow hn h)
  apply har
  have hp : 0 < a := by linarith
  rw [show a = 1/(2*(1/(2*a))) by field_simp, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  exact div_mem (one_mem _) (mul_mem two_rad hr)

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
