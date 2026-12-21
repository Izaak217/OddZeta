module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchFourier
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A maximal frequency and its lift to a unit · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {e M Q : ℕ} [NeZero e] [NeZero Q]

/-- Unnormalized Fourier coefficient with a positive phase. -/
def W (w : ZMod Q → ℂ) (v : ZMod Q) : ℂ := ∑ b, w b * stdAddChar (b * v)

/-- The transform agrees with the standard one, at the negative frequency. -/
theorem W_neg (w : ZMod Q → ℂ) (v : ZMod Q) : W w (-v) = dft w v := by
  simp only [W, dft_apply, smul_eq_mul, mul_neg, mul_comm (w _)]

omit [NeZero e] in
/-- A nonzero Fourier coefficient detects the character of an eigenarray. -/
theorem frequency_character (χ : AddChar (ZMod e) ℂ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    {v : ZMod Q} (hv : W w v ≠ 0) : stdAddChar ((M : ZMod Q) * v) = χ 1 := by
  have ht : (χ 1)⁻¹ * stdAddChar ((M : ZMod Q) * v) * W w v = 1 * W w v := by
    rw [one_mul, W, mul_sum, ← Equiv.sum_comp (Equiv.addRight (M : ZMod Q))
      (fun b => w b * stdAddChar (b * v))]
    refine sum_congr rfl fun b _ => ?_
    rw [Equiv.coe_addRight, hc, add_mul, AddChar.map_add_eq_mul]
    ring
  have hn : χ 1 ≠ 0 := by
    have he : χ 1 * χ (-1) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)
  exact ((inv_mul_eq_one₀ hn).mp (mul_right_cancel₀ hv ht)).symm

/-- The unit-divisor decomposition yields a divisor of the label order M.
Indeed, the order of the detected character divides the complementary factor. -/
theorem lift_frequency (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) {v : ZMod Q} (hv : stdAddChar ((M : ZMod Q) * v) = χ 1) :
    ∃ g : ℕ, ∃ u : (ZMod Q)ˣ, 0 < g ∧ g ∣ M ∧ v = u.val * g := by
  obtain ⟨g, hg, a, ha, rfl⟩ := eq_unit_mul_divisor v
  refine ⟨g, ha.unit, Nat.pos_of_dvd_of_pos hg (NeZero.pos Q), ?_, rfl⟩
  obtain ⟨n, hn⟩ := hg
  have ht : χ (n : ZMod e) = χ 0 := by
    rw [← Nat.smul_one_eq_cast, AddChar.map_nsmul_eq_pow, ← hv,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, show (n : ZMod Q) * (M * (a * g)) =
        M * a * ((g : ZMod Q) * n) by ring, ← Nat.cast_mul, ← hn, ZMod.natCast_self,
      mul_zero, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hi ht)
  refine ⟨j, Nat.eq_of_mul_eq_mul_left (NeZero.pos e) ?_⟩
  rw [← hQ, hn, hj]
  ring

/-- Choose the largest Fourier coefficient and send its divisor to that frequency
by an automorphism of the full group of phases. The trivial character is allowed. -/
theorem maximal_frequency (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ) (hw : w ≠ 0)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b) :
    ∃ g : ℕ, ∃ u : (ZMod Q)ˣ, 0 < g ∧ g ∣ M ∧ W w (u.val * g) ≠ 0 ∧
      ∀ v, ‖W w v‖ ≤ ‖W w (u.val * g)‖ := by
  obtain ⟨v, _, hm⟩ := exists_max_image univ (fun b => ‖W w b‖) univ_nonempty
  have hv : W w v ≠ 0 := by
    intro hz
    apply hw
    apply dft.injective
    rw [map_zero]
    ext1 b
    rw [← W_neg, Pi.zero_apply]
    have hl := hm (-b) (mem_univ _)
    rw [hz, norm_zero] at hl
    exact norm_le_zero_iff.mp hl
  obtain ⟨g, u, hg, hd, rfl⟩ := lift_frequency hQ χ hi (frequency_character χ w hc hv)
  exact ⟨g, u, hg, hd, hv, fun b => hm b (mem_univ _)⟩


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
