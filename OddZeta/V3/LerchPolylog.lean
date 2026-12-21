module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-way recovery of polylogarithms and shifted grids · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod

variable {N : ℕ} [NeZero N] {z : ℂ} {a : ℝ}

/-- The residue coordinate used for the shift u/q has denominator qN before reduction. -/
theorem grid_rational (j : ZMod N) (z : ℂ) (k u : ℕ) {q : ℕ} (hq : 0 < q) :
    grid N z k ((u : ℝ) / q) j =
      phi (z ^ N) k (((u + q * j.val : ℕ) : ℝ) / ((q * N : ℕ) : ℝ)) := by
  rw [grid]
  congr 1
  push_cast
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  field_simp
  ring

/-- Shift windows (4) for the full shifted residue grid and any periodic profile. -/
theorem twist_rational (c : ZMod N → ℂ) (hz : ‖z‖ < 1) (k : ℕ) {u q : ℕ}
    (hu : 0 < u) (hq : 0 < q) :
    twist c z k ((u : ℝ) / q) = (N : ℂ)⁻¹ ^ k *
      ∑ j : ZMod N, c j * z ^ j.val *
        phi (z ^ N) k (((u + q * j.val : ℕ) : ℝ) / ((q * N : ℕ) : ℝ)) := by
  rw [twist_eq_sum_residue c hz k (by positivity), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [residue, grid_rational j z k u hq, div_eq_mul_inv, inv_pow]
  ring

/-- First formula in Shift windows (4). The full block is indexed by positive residues 1 to N. -/
theorem li_eq_grid (N : ℕ) [NeZero N] (hz : ‖z‖ < 1) (k : ℕ) :
    li z k = (N : ℂ)⁻¹ ^ k *
      ∑ j : ZMod N, z ^ (j.val + 1) * grid N z k 1 j := by
  have ht : phi z k 1 = twist (fun _ : ZMod N => 1) z k 1 := by
    simp only [phi, twist, one_mul]
  rw [li_eq_mul_phi, ht, twist_eq_sum_residue _ hz k (by norm_num), mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [residue, pow_succ, div_eq_mul_inv, inv_pow]
  ring

/-- The diagonal reweighting of positive-index polylogarithm samples is invertible. -/
def liScale (N : ℕ) [NeZero N] (hz0 : z ≠ 0) :
    (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit
    (Units.mk0 (z * stdAddChar (-i))
      (mul_ne_zero hz0 (norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero))))

/-- The square map from the full shift grid to the polylogarithms at the N roots. -/
def liFourier (N : ℕ) [NeZero N] (hz0 : z ≠ 0) (k : ℕ) :
    (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  (gridFourier N hz0 k).trans (liScale N hz0)

/-- The square map evaluates at the desired analytic arguments. -/
theorem liFourier_apply (i : ZMod N) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    liFourier N hz0 k (grid N z k 1) i = li (z * stdAddChar (-i)) k := by
  change z * stdAddChar (-i) * gridFourier N hz0 k (grid N z k 1) i = _
  rw [gridFourier_apply i hz hz0 k (by norm_num), li_eq_mul_phi]

/-- Recover the whole grid by applying the inverse of the square map. -/
theorem grid_eq_liFourier_symm (N : ℕ) [NeZero N] (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    grid N z k 1 = (liFourier N hz0 k).symm (fun i => li (z * stdAddChar (-i)) k) := by
  apply (liFourier N hz0 k).injective
  rw [LinearEquiv.apply_symm_apply]
  exact funext fun i => liFourier_apply i hz hz0 k

/-- A negative Fourier exponent at the least representative. -/
theorem phase_negative (i j : ZMod N) :
    stdAddChar (-(i * j)) = (stdAddChar i ^ j.val)⁻¹ := by
  rw [AddChar.map_neg_eq_inv, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_comm j]

/-- The inverse matrix in actual positive coordinates, including the last shift 1. -/
theorem grid_eq_li_sum (j : ZMod N) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    grid N z k 1 j = (N : ℂ) ^ (k - 1) * (z ^ (j.val + 1))⁻¹ *
      ∑ i : ZMod N, (stdAddChar i ^ (j.val + 1))⁻¹ * li (z * stdAddChar i) k := by
  rw [grid_from_modes j hz hz0 k (by norm_num), dft_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have hi : stdAddChar i ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  rw [smul_eq_mul, phase_negative, li_eq_mul_phi, modes, pow_succ z, pow_succ (stdAddChar i),
    show (N : ℂ) ^ k = (N : ℂ) ^ (k - 1) * (N : ℂ) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
  field_simp

/-- Complete Lerch (3) at every rational shift and order, for any nonzero complex root in
the open disk. No real choice of the root is needed. -/
theorem phi_eq_li_sum (N : ℕ) [NeZero N] (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    {h k : ℕ} (hh : 0 < h) (hhN : h ≤ N) (hk : 0 < k) :
    phi (z ^ N) k ((h : ℝ) / N) = (N : ℂ) ^ (k - 1) * (z ^ h)⁻¹ *
      ∑ i : ZMod N, (stdAddChar i ^ h)⁻¹ * li (z * stdAddChar i) k := by
  let j : ZMod N := ((h - 1 : ℕ) : ZMod N)
  have hj : j.val + 1 = h := by
    rw [show j = ((h - 1 : ℕ) : ZMod N) from rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hh]
  have he := grid_eq_li_sum j hz hz0 hk
  rw [grid, ← Nat.cast_add_one, hj] at he
  exact he

/-- Distribution to a common multiple of the radical level, at positive order. -/
theorem li_distribution (N : ℕ) [NeZero N] (hz : ‖z‖ < 1) {k : ℕ} (hk : 0 < k) :
    li (z ^ N) k = (N : ℂ) ^ (k - 1) * ∑ i : ZMod N, li (z * stdAddChar i) k := by
  by_cases hz0 : z = 0
  · simp [hz0, li_eq_mul_phi, zero_pow (NeZero.ne N)]
  have he := phi_eq_li_sum N hz hz0 (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl hk
  simp only [div_self (NeZero.ne (N : ℝ)), phase_pow_period, inv_one, one_mul] at he
  rw [li_eq_mul_phi, he]
  field_simp

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
