module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixEllipticBounds
public import OddZeta.V3.OrdinaryMixRootOracle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixEllipticOracle · v3.0.0

A certified rational algorithm for K(m) on rational parameters
between zero and one third, including the mixed example K(1/3).
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology

namespace Oracle

open SquareChart Legendre.Forms

/-- Rational radicand for the sampled reciprocal square root. -/
def argument (m t : ℚ) : ℚ :=
  (((1-t)^2 + t^2)*((1-t)^2 + (1-m)*t^2))⁻¹

/-- Sample by an integer square root after clearing the rational denominator. -/
def ellipticNode (m t : ℚ) (k : ℕ) : ℚ := root (argument m t) k

/-- Finite rational quadrature. -/
def elliptic (m : ℚ) : Enclosure := quad 54 (ellipticNode m)

/-- On the square chart the complete integral has no endpoint singularity. -/
theorem elliptic_eq {m : ℝ} (hm : m ≤ 1/3) :
    K m = ∫ t in (0:ℝ)..1, 1/Real.sqrt (rad m t) := by
  have hs : coord 1 = 1 := by norm_num [coord,den]
  have h := transform (m := m) (r := 1) (by linarith) zero_lt_one
    ⟨zero_lt_one,le_rfl⟩ 0
  simp only [hs,zero_mul,sub_zero,div_one,one_mul] at h
  rw [K,F,h]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [rad]
  have hd := den_pos zero_lt_one t
  simpa only [one_mul] using mul_div_mul_right (1:ℝ) (Real.sqrt (den 0 t * den m t)) hd.ne'

/-- The integer square root gives the required error at every rational node. -/
theorem elliptic_nodes {m : ℚ} (hm : m ≤ 1/3) :
    Nodes (fun t => 1/Real.sqrt (rad m t)) (ellipticNode m) := by
  intro t _ _ k hk
  have hm' : (m:ℝ) ≤ 1/3 := by
    have h : (m:ℝ) ≤ ((1/3:ℚ):ℝ) := by exact_mod_cast hm
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  have he : (argument m t:ℝ) = (rad m t)⁻¹ := by
    simp [argument,rad,den]
  have hq : 0 ≤ argument m t := by
    have hq' : (0:ℝ) ≤ argument m t := he.symm ▸ (inv_nonneg.mpr (rad_pos hm' _).le)
    exact_mod_cast hq'
  have h := root_error hq hk
  rw [he,Real.sqrt_inv,← one_div] at h
  exact h

/-- Correctness for arbitrary positive precision. -/
theorem elliptic_valid {m : ℚ} (hm : 0 ≤ m) (hm' : m ≤ 1/3) :
    Brackets (K m) (elliptic m) := by
  have hr : (m:ℝ) ≤ 1/3 := by
    have h : (m:ℝ) ≤ ((1/3:ℚ):ℝ) := by exact_mod_cast hm'
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  have hc : Continuous (fun t => rad m t) := by unfold rad den; fun_prop
  have hf : Continuous (fun t => 1/Real.sqrt (rad m t)) :=
    continuous_const.div hc.sqrt (fun t => (Real.sqrt_pos.mpr (rad_pos hr t)).ne')
  rw [elliptic_eq hr]
  exact quad_valid (by decide) hf (elliptic_lip (by exact_mod_cast hm) hr) (elliptic_nodes hm')

/-- The particular elliptic coefficient in the four-entry selection. -/
theorem third_valid : Brackets (K (1/3)) (elliptic (1/3)) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    elliptic_valid (m := 1/3) (by norm_num) le_rfl

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
