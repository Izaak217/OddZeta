module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingFrequency
public import OddZeta.V3.LerchOrdinaryFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elimination of fixed units and normalization of archimedean tests · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod
open scoped ComplexConjugate

variable {e M Q : ℕ} [NeZero Q] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nontrivial eigencomponent of a relation modulo a fixed subspace is a true
zero relation. In particular absolute logarithms need not annihilate that space. -/
theorem fixed_zero (he : 1 < e) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M)) :
    (∑ b, w b • x b) = 0 := by
  have h1 : χ 1 ≠ 1 := by
    intro h
    rw [← AddChar.map_zero_eq_one χ] at h
    have hz := hi h
    have hd : e ∣ 1 := (ZMod.natCast_eq_zero_iff 1 e).mp (by simpa only [Nat.cast_one] using hz)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) he) hd
  have h0 : χ 1 ≠ 0 := by
    have he' : χ 1 * χ (-1) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact left_ne_zero_of_mul (he'.trans_ne one_ne_zero)
  have hr : χ 1 • (∑ b, w b • x b) = (∑ b, w b • x b) := by
    conv_rhs => rw [← hρ _ hU]
    rw [smul_sum, ← Equiv.sum_comp (Equiv.addRight (M : ZMod Q))
      (fun b => χ 1 • w b • x b), map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Equiv.coe_addRight, _root_.map_smul, hx, hc, smul_smul, mul_inv_cancel_left₀ h0]
  have hs : (χ 1 - 1) • (∑ b, w b • x b) = 0 := by rw [sub_smul, hr, one_smul, sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr h1)

/-- Reflect outside points radially into the disk, preserving their arguments. -/
def disk (t : ℂ) : ℂ := if ‖t‖ ≤ 1 then t else (star t)⁻¹

/-- The radius of the reflected number. -/
theorem norm_disk (t : ℂ) : ‖disk t‖ = min ‖t‖ ‖t‖⁻¹ := by
  rw [disk]
  split_ifs with h
  · by_cases h0 : t = 0
    · simp [h0]
    have hp := norm_pos_iff.mpr h0
    exact (min_eq_left (h.trans ((one_le_inv₀ hp).mpr h))).symm
  · have ht : 1 < ‖t‖ := lt_of_not_ge h
    rw [norm_inv, norm_star, min_eq_right ((inv_lt_one_of_one_lt₀ ht).le.trans ht.le)]

/-- Reflection always gives a point of the closed disk. -/
theorem norm_disk_le (t : ℂ) : ‖disk t‖ ≤ 1 := by
  rw [disk]
  split_ifs with h
  · exact h
  · rw [norm_inv, norm_star]
    exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le

/-- Reflection across the circle alters minus the log absolute value by
a constant independent of the multiplying phase. -/
theorem disk_log {t η : ℂ} (hη : ‖η‖ = 1) (hn : t * η ≠ 1) :
    disk t * η ≠ 1 ∧ Ordinary.logValue (t * η) =
      Ordinary.logValue (disk t * η) + (if ‖t‖ ≤ 1 then 0 else -(Real.log ‖t‖ : ℂ)) := by
  rw [disk]
  split_ifs with h
  · exact ⟨hn, (add_zero _).symm⟩
  have ht : 1 < ‖t‖ := lt_of_not_ge h
  have ht0 : t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu : (star t)⁻¹ * η ≠ 1 := by
    intro he
    have hn' := congrArg norm he
    rw [norm_mul, norm_inv, norm_star, hη, mul_one, norm_one] at hn'
    exact (inv_lt_one_of_one_lt₀ ht).ne hn'
  refine ⟨hu, ?_⟩
  have he : ‖1 - t * η‖ = ‖t‖ * ‖1 - (star t)⁻¹ * η‖ := by
    have hm : star η * η = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη,
        one_pow, Complex.ofReal_one]
    calc
      _ = ‖star (1 - t * η) * η‖ := by rw [norm_mul, hη, mul_one, norm_star]
      _ = ‖-(star t) * (1 - (star t)⁻¹ * η)‖ := by
        congr 1
        rw [star_sub, star_one, star_mul, sub_mul, one_mul, mul_comm (star η),
          mul_assoc, hm, mul_one, neg_mul, mul_sub, mul_one,
          mul_inv_cancel_left₀ (star_ne_zero.mpr ht0)]
        ring
      _ = _ := by rw [norm_mul, norm_neg, norm_star]
  rw [Ordinary.logValue, Ordinary.logValue, he,
    Real.log_mul (norm_ne_zero_iff.mpr ht0) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu.symm)),
    Complex.ofReal_add]
  ring


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
