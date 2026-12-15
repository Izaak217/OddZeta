module

import Batteries.Tactic.Lint
public import OddZeta.Counting
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysBumps · v0.3.1

Positive Fejer kernels for finite-type inhomogeneous approximation.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {H : ℕ}

/-- Normalized power of the geometric sum with central coefficient one. -/
def bump (m H : ℕ) (x : ℝ) : ℝ :=
  (gridLen (m*H):ℝ) * sampledKernel m H x

/-- Nonnegativity on the entire circle. -/
theorem bump_nonneg (m : ℕ) (hH : 0 < H) (x : ℝ) : 0 ≤ bump m H x :=
  mul_nonneg (Nat.cast_nonneg _) (sampledKernel_nonneg _ hH x)

/-- Exact finite expansion. -/
theorem bump_sum (m H : ℕ) (x : ℝ) :
    (bump m H x:ℂ) = ∑ k ∈ band (m*H), kernelCoef m H k * wave (k*x) := by
  have hp := gridLen_pos (m*H)
  rw [bump,Complex.ofReal_mul,Complex.ofReal_natCast,sampledKernel_eq,
    ← sum_div,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

/-- The quadratic kernel has central mass H times the sampling length. -/
theorem quadratic_mass (H : ℕ) :
    kernelMass 1 H = (gridLen (1*H):ℝ) * H := by
  have hs (j : Fin H × Fin H) :
      ∑ n ∈ range (gridLen (1*H)), wave (diffMode j * ((n:ℝ)/gridLen (1*H))) =
        if j.1 = j.2 then (gridLen (1*H):ℂ) else 0 := by
    have hm : diffMode j ∈ band (1*H) := by
      rw [diffMode,band,mem_Icc]
      push_cast
      constructor <;> omega
    have he := sampleCoef_wave hm (zero_band _)
    have hz : 0 = diffMode j ↔ j.1 = j.2 := by
      rw [diffMode,eq_comm,sub_eq_zero]
      simp [Fin.val_inj]
    simpa only [sampleCoef,Int.cast_zero,neg_zero,zero_mul,wave_zero,mul_one,hz] using he
  apply Complex.ofReal_injective
  simp only [kernelMass,kernelPow,mul_one,Complex.ofReal_sum,waveSum_sq,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm]
  simp_rw [hs]
  simp [Fintype.sum_prod_type,mul_comm]

/-- The quadratic normalization simplifies to the usual Fejer kernel. -/
theorem quadratic (hH : 0 < H) (x : ℝ) :
    bump 1 H x = ‖waveSum H x‖^2 / H := by
  have hp := gridLen_pos (1*H)
  rw [bump,sampledKernel,kernelPow,mul_one,quadratic_mass]
  field_simp

/-- On the complement of the target interval the quartic kernel is
dominated by the quadratic kernel with a uniform small factor. -/
theorem quartic_tail (hH : 0 < H) {x δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ distZ x) :
    bump 2 H x ≤ 5/((H:ℝ)*δ)^2 * bump 1 H x := by
  have hp := (waveSum_bound H (hδ.trans_le hx)).trans
    ((inv_le_inv₀ (hδ.trans_le hx) hδ).mpr hx)
  have hg : (gridLen (2*H):ℝ) ≤ 5*H := by
    exact_mod_cast (show gridLen (2*H) ≤ 5*H by unfold gridLen; omega)
  rw [quadratic hH,bump,sampledKernel]
  have hk := kernelMass_pos 2 hH
  have h₁ : kernelPow 2 H x ≤ ‖waveSum H x‖^2 * (δ⁻¹)^2 := by
    rw [kernelPow,show 2*2 = 2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity)
  apply (mul_le_mul hg (div_le_div₀ (by positivity) h₁ (by positivity) (kernelMass_lower 2 H)) (by unfold kernelPow; positivity) (by positivity)).trans
  norm_num
  field_simp
  exact le_rfl

end OddZeta.GraphSieve
end

#lint+ docBlameThm
