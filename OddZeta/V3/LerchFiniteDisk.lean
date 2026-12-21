module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchFiniteNorm
public import OddZeta.V3.LerchFiniteArch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of the reflected radical · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Lerch.Damping


open Finset
open scoped Classical

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Reflection in the unit circle sends a power of an embedded radical to
one of the two allowed powers. Both have a common separation exponent. -/
theorem disk_separation (x : K) (hx0 : x ≠ 0) (hx : ∀ m : ℕ, 0 < m → x^m ≠ 1) :
    ∃ D : ℕ, ∀ (σ : K →+* ℂ) (t : ℂ) (e M : ℕ), 0 < e → 0 < M → t^e = σ x →
      disk t ≠ 0 ∧ (M:ℝ) ≤ ‖1 - ((disk t)^e)^M‖ * (2:ℝ) ^ (D*M) := by
  obtain ⟨D₁,h₁⟩ := power_separation x hx
  have hxi (m : ℕ) (hm : 0 < m) : (x⁻¹)^m ≠ 1 := by simpa [inv_pow] using hx _ hm
  obtain ⟨D₂,h₂⟩ := power_separation x⁻¹ hxi
  refine ⟨D₁+D₂, fun σ t e M he hm h => ?_⟩
  have ht : t ≠ 0 := by
    intro heq
    rw [heq, zero_pow he.ne'] at h
    exact hx0 (σ.injective (by rw [map_zero, h]))
  have hb (A : ℝ) (hA : 0 ≤ A) (D : ℕ) (hd : D ≤ D₁ + D₂)
      (hh : (M : ℝ) ≤ A * 2^(D*M)) :
      (M : ℝ) ≤ A * 2^((D₁+D₂)*M) :=
    hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hd)) hA)
  rw [disk]
  split_ifs
  · rw [h]
    exact ⟨ht,hb _ (norm_nonneg _) _ (Nat.le_add_right _ _) (h₁ σ M hm)⟩
  · constructor
    · exact inv_ne_zero (by simpa using ht)
    rw [inv_pow, ← star_pow,h, ← star_inv₀, ← star_pow, show (1:ℂ) - star ((σ x)⁻¹ ^ M) =
      star (1 - (σ x)⁻¹ ^ M) by rw [star_sub, star_one], norm_star, ← map_inv₀]
    exact hb _ (norm_nonneg _) _ (Nat.le_add_left _ _) (h₂ σ M hm)

end OddZeta.V3.Lerch.Damping

#lint+ docBlameThm
