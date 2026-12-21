module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier recovery for all rational shifts and periodic twists · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod

variable {N : ℕ} [NeZero N] {z : ℂ} {a : ℝ}

/-- A standard additive character is an actual root of unity of the required order dividing N. -/
theorem phase_pow_period (j : ZMod N) : stdAddChar j ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- The phase has unit complex norm. -/
theorem phase_norm (j : ZMod N) : ‖stdAddChar j‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

/-- The standard additive characters give every complex root, with no repetitions. -/
theorem phase_unique {w : ℂ} (hw : w ^ N = 1) :
    ∃! j : ZMod N, stdAddChar j = w := by
  have hw0 : w ≠ 0 := by
    intro h
    simp [h, zero_pow (NeZero.ne N)] at hw
  let u : rootsOfUnity N ℂ := ⟨Units.mk0 w hw0, by
    rw [mem_rootsOfUnity']
    exact hw⟩
  obtain ⟨j, hj⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar N u
  have he : stdAddChar j = w := congrArg (fun v : rootsOfUnity N ℂ => (v.val : ℂ)) hj
  exact ⟨j, he, fun i hi => ZMod.injective_stdAddChar (hi.trans he.symm)⟩

/-- Multiplying the damping factor by an additive character gives the corresponding profile. -/
theorem phi_phase (i : ZMod N) (z : ℂ) (k : ℕ) (a : ℝ) :
    phi (z * stdAddChar i) k a = twist (fun j => stdAddChar (j * i)) z k a := by
  unfold phi twist
  refine tsum_congr fun n => ?_
  dsimp only
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, mul_pow, mul_comm (z ^ n), mul_div_assoc]

/-- All positive-sign phase samples at one shift, indexed by their frequencies. -/
def modes (N : ℕ) [NeZero N] (z : ℂ) (k : ℕ) (a : ℝ) (i : ZMod N) : ℂ :=
  phi (z * stdAddChar i) k a

/-- Shift windows (4), second formula, in diagonal-times-Fourier form. -/
theorem modes_apply (i : ZMod N) (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    modes N z k a i = dft (residue N z k a) (-i) := by
  rw [modes, phi_phase, twist_eq_sum_residue _ hz k ha, dft_apply]
  simp only [mul_neg, neg_neg, smul_eq_mul]

/-- Inverting the phase samples recovers the full weighted residue vector. -/
theorem dft_modes (N : ℕ) [NeZero N] (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    dft (modes N z k a) = fun j => (N : ℂ) * residue N z k a j := by
  rw [show modes N z k a = fun i => dft (residue N z k a) (-i) from
    funext fun i => modes_apply i hz k ha, dft_comp_neg, dft_dft]
  simp only [neg_neg, smul_eq_mul]

/-- Every individual unscaled shift is obtained by Fourier inversion. -/
theorem grid_from_modes (j : ZMod N) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) (ha : 0 < a) :
    grid N z k a j = (N : ℂ) ^ k / ((N : ℂ) * z ^ j.val) * dft (modes N z k a) j := by
  simp only [dft_modes N hz k ha, residue]
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  field_simp

/-- Diagonal scaling of the residue coordinates is an isomorphism at nonzero damping. -/
def gridScale (N : ℕ) [NeZero N] (hz0 : z ≠ 0) (k : ℕ) :
    (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfUnit
    (Units.mk0 (z ^ j.val / (N : ℂ) ^ k)
      (div_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (NeZero.ne _))))

/-- This is the full square matrix taking the unweighted residue block to the phase samples.
The output at index i uses the negative sign in Mathlib's DFT. -/
def gridFourier (N : ℕ) [NeZero N] (hz0 : z ≠ 0) (k : ℕ) :
    (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  (gridScale N hz0 k).trans dft

/-- The isomorphism is realized by the actual series. -/
theorem gridFourier_apply (i : ZMod N) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) (ha : 0 < a) :
    gridFourier N hz0 k (grid N z k a) i = phi (z * stdAddChar (-i)) k a := by
  change dft (residue N z k a) i = modes N z k a (-i)
  rw [modes_apply _ hz k ha, neg_neg]

/-- All linear ranks of sets of blocks are preserved by this invertible sampling operation. -/
theorem gridFourier_finrank (hz0 : z ≠ 0) (k : ℕ) (U : Submodule ℂ (ZMod N → ℂ)) :
    Module.finrank ℂ (U.map (gridFourier N hz0 k).toLinearMap) = Module.finrank ℂ U :=
  (gridFourier N hz0 k).finrank_map_eq U

/-- Fourier coefficients with the factor 1/N included, as in the synthesis (5). -/
def coefficients (N : ℕ) [NeZero N] : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  dft.trans (LinearEquiv.smulOfUnit (Units.mk0 (N : ℂ)⁻¹ (inv_ne_zero (NeZero.ne _))))

/-- Normalization of the profile coefficients. -/
theorem coefficients_apply (c : ZMod N → ℂ) (i : ZMod N) :
    coefficients N c i = (N : ℂ)⁻¹ * dft c i := rfl

/-- Rank is preserved for any chosen space of periodic profiles. -/
theorem coefficients_finrank (U : Submodule ℂ (ZMod N → ℂ)) :
    Module.finrank ℂ (U.map (coefficients N).toLinearMap) = Module.finrank ℂ U :=
  (coefficients N).finrank_map_eq U

/-- Finite Fourier inversion of periodic profiles, with the character evaluated at n. -/
theorem coefficients_eval (c : ZMod N → ℂ) (n : ℕ) :
    c n = ∑ i : ZMod N, coefficients N c i * stdAddChar i ^ n := by
  have he := congrFun (dft.symm_apply_apply c) (n : ZMod N)
  rw [invDFT_apply, smul_eq_mul, mul_sum] at he
  refine he.symm.trans (sum_congr rfl fun i _ => ?_)
  rw [coefficients_apply, smul_eq_mul, mul_comm i, ← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow, mul_assoc, mul_comm (dft c i)]

/-- The periodic twist is the indicated linear combination of ordinary Lerch values. -/
theorem twist_eq_sum_modes (c : ZMod N → ℂ) (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    twist c z k a = ∑ i : ZMod N, coefficients N c i * modes N z k a i := by
  rw [twist_eq_sum_residue c hz k ha]
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have he (j : ZMod N) : residue N z k a j =
      (N : ℂ)⁻¹ * dft (modes N z k a) j := by
    rw [dft_modes N hz k ha, inv_mul_cancel_left₀ hN]
  simp only [he, coefficients_apply, dft_apply, mul_sum, sum_mul, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm i j]
  ring

/-- A twist of any conductor dividing the grid period is recovered without changing the
character values at nonunits of the larger modulus. -/
theorem dirichlet_eq_sum_grid {d p : ℕ} (hd : d ∣ N) (χ : DirichletCharacter ℂ d)
    (hp : 1 < p) (k : ℕ) (ha : 0 < a) :
    dirichlet χ p k a = ∑ j : ZMod N, χ (ZMod.castHom hd (ZMod d) j) *
      residue N (p : ℂ)⁻¹ k a j := by
  rw [dirichlet, ← twist_lift hd, twist_eq_sum_residue _ (norm_reciprocal_lt_one hp) k ha]
  rfl

/-- Primitive twists allow the usual Gauss-sum version of the same formula, in either parity. -/
theorem dirichlet_primitive {p : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hp : 1 < p) (k : ℕ) (ha : 0 < a) :
    dirichlet χ p k a = ∑ i : ZMod N,
      (N : ℂ)⁻¹ * (χ⁻¹ (-i) * gaussSum χ stdAddChar) * modes N (p : ℂ)⁻¹ k a i := by
  rw [dirichlet, twist_eq_sum_modes _ (norm_reciprocal_lt_one hp) k ha]
  simp only [coefficients_apply, hχ.fourierTransform_eq_inv_mul_gaussSum]

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
