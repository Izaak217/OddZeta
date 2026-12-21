module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixRadical
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixGammaChart · v3.0.0

The elementary substitution for the complete rational beta integral
in Darling, Prop. 3, Hexagon 2612.02173v1. The positive radical is
realized below through the explicit standard étale chart.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace BetaCover

open Real Set Cover

variable {m a b : ℕ} {s x y : ℝ}

/-- Common denominator in the positive Darling substitution. -/
def den (m : ℕ) (s : ℝ) : ℝ := s^m + (1-s)^m

/-- Parametrization of the real beta segment. -/
def coord (m : ℕ) (s : ℝ) : ℝ := s^m / den m s

/-- Its nonnegative derivative on the open segment. -/
def speed (m : ℕ) (s : ℝ) : ℝ :=
  m * s^(m-1) * (1-s)^(m-1) / den m s ^ 2

/-- The parameter denominator cannot vanish at either endpoint. -/
theorem den_pos (m : ℕ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < den m s := by
  rcases hs.1.eq_or_lt with h|h
  · rw [den,← h,sub_zero,one_pow]
    exact add_pos_of_nonneg_of_pos (by positivity) one_pos
  exact add_pos_of_pos_of_nonneg (pow_pos h _) (pow_nonneg (sub_nonneg.mpr hs.2) _)

/-- The scaled coordinate is continuous on the closed segment. -/
theorem coord_cont (m : ℕ) : ContinuousOn (coord m) (Icc (0:ℝ) 1) :=
  (continuousOn_id.pow _).div
    ((continuousOn_id.pow _).add ((continuousOn_const.sub continuousOn_id).pow _))
    (fun _ hs => (den_pos m hs).ne')

/-- Derivative calculation for the change of variables. -/
theorem deriv (hm : 0 < m) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (coord m) (speed m s) s := by
  have hd := (hasDerivAt_pow m s).add
    (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).pow m)
  unfold coord speed
  convert (hasDerivAt_pow m s).div hd (den_pos m hs).ne' using 1
  · rfl
  dsimp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,den]
  rw [show s^m = s^(m-1)*s by rw [← pow_succ,Nat.sub_add_cancel hm],
    show (1-s)^m = (1-s)^(m-1)*(1-s) by rw [← pow_succ,Nat.sub_add_cancel hm]]
  ring

/-- One factor of the Jacobian cancels exactly one singular power and
leaves an integral power of the positive radical in the denominator. -/
theorem cancel (hm : 0 < m) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    (x^m/y)^((a:ℝ)/m-1) * (x^(m-1)/y) = x^(a-1) / (y^((m:ℝ)⁻¹))^a := by
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h₀ : (x^m / y)^(a/(m:ℝ)) = x^a / (y^((m:ℝ)⁻¹))^a := by
    rw [div_rpow (by positivity) hy.le,← rpow_natCast_mul hx.le,
      ← rpow_mul_natCast hy.le,mul_div_cancel₀ (a:ℝ) hm',
      rpow_natCast,inv_mul_eq_div]
  rw [rpow_sub_one (by positivity),h₀,
    show x^m = x^(m-1)*x by rw [← pow_succ,Nat.sub_add_cancel hm],
    show x^a = x^(a-1)*x by rw [← pow_succ,Nat.sub_add_cancel ha]]
  field_simp

/-- The full pullback on the interior, before endpoint continuation. -/
theorem pull (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Ioo (0:ℝ) 1) :
    (coord m s)^((a:ℝ)/m-1) * (1-coord m s)^((b:ℝ)/m-1) * speed m s =
      m * s^(a-1) * (1-s)^(b-1) / (den m s^((m:ℝ)⁻¹))^(a+b) := by
  have hd := den_pos m (Ioo_subset_Icc_self hs)
  have ht := sub_pos.mpr hs.2
  have he : 1-coord m s = (1-s)^m / den m s := by
    rw [coord]
    field_simp
    unfold den
    ring
  rw [he,coord,speed]
  calc
    _ = m * ((s^m/den m s)^((a:ℝ)/m-1) * (s^(m-1)/den m s)) *
        (((1-s)^m/den m s)^((b:ℝ)/m-1) * ((1-s)^(m-1)/den m s)) := by
      ring
    _ = _ := by rw [cancel hm ha hs.1 hd,cancel hm hb ht hd,pow_add]; ring

end BetaCover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
