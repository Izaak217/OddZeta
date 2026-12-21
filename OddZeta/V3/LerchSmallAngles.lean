module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSmallSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact shifted logarithms for conductors 5, 8 and 12 · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Character

variable {f r : ℕ} [NeZero f]

/-- Real expression of the squared cyclotomic distance. -/
theorem square_angle (n : ℕ) : square (n : ZMod f) =
    2 - 2 * Real.cos (2 * Real.pi * n / f) := by
  apply Complex.ofReal_injective
  have he : ZMod.stdAddChar (n : ZMod f) =
      Complex.exp (((2 * Real.pi * n / f : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring
  rw [square_eq, phase_neg, sub_sub, Complex.add_conj, he, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

/-- Negation does not change the squared cyclotomic distance. -/
theorem square_neg (a : ZMod f) : square (-a) = square a := by
  apply Complex.ofReal_injective
  rw [square_eq, square_eq, neg_neg]
  ring

/-- The Gauss normalization of a real signed pair is the difference of its squared distances. -/
theorem ValidSigns.gauss_eq (h : ValidSigns f r) :
    gauss h.character = (square (r : ZMod f) : ℂ) - (square (1 : ZMod f) : ℂ) := by
  rw [gauss, gaussSum, h.sum, square_eq, square_eq]
  ring

/-- For these primitive even characters the weighted logarithmic transform is a ratio
of two explicit positive real quantities. -/
theorem ValidSigns.value_eq (h : ValidSigns f r) :
    ((square (r : ZMod f) : ℂ) - (square (1 : ZMod f) : ℂ)) * h.index.value =
      (Real.log (square (r : ZMod f) / square (1 : ZMod f)) : ℂ) := by
  let _ := h.nontrivial
  have he := Character.projected_gauss h.index 1
  change ∑ a : (ZMod f)ˣ, h.character⁻¹ a * projected 1 (a.val * (1 : (ZMod f)ˣ).val) =
    h.character (1 : (ZMod f)ˣ) * gauss h.character * h.index.value at he
  simp only [Units.val_one, mul_one, map_one, one_mul, h.gauss_eq] at he
  have hs : ∑ a : (ZMod f)ˣ, h.character⁻¹ a * projected 1 a.val =
      ∑ a : ZMod f, h.character⁻¹ a * projected 1 a := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
    intro a ha
    rw [MulChar.map_nonunit _ (show ¬IsUnit a from fun h => ha ⟨h.unit, h.unit_spec⟩), zero_mul]
  rw [← he, hs, h.sum, projected_one_square one_ne_zero,
    projected_one_square (neg_ne_zero.mpr one_ne_zero), projected_one_square h.node,
    projected_one_square (neg_ne_zero.mpr h.node), square_neg, square_neg,
    Real.log_div (square_pos h.node).ne' (square_pos one_ne_zero).ne', Complex.ofReal_sub]
  ring

/-- At conductor eight the two distances are 2 minus and plus the square root of 2. -/
theorem squares_eight :
    square (1 : ZMod 8) = 2 - Real.sqrt 2 ∧ square (3 : ZMod 8) = 2 + Real.sqrt 2 := by
  have h1 := square_angle (f := 8) 1
  have h3 := square_angle (f := 8) 3
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one] at h1 h3
  rw [show 2 * Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four] at h1
  rw [show 2 * Real.pi * 3 / 8 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four] at h3
  constructor
  · rw [h1]; ring
  · rw [h3]; ring

/-- At conductor twelve the two distances are 2 minus and plus the square root of 3. -/
theorem squares_twelve :
    square (1 : ZMod 12) = 2 - Real.sqrt 3 ∧ square (5 : ZMod 12) = 2 + Real.sqrt 3 := by
  have h1 := square_angle (f := 12) 1
  have h5 := square_angle (f := 12) 5
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one] at h1 h5
  rw [show 2 * Real.pi / 12 = Real.pi / 6 by ring, Real.cos_pi_div_six] at h1
  rw [show 2 * Real.pi * 5 / 12 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_six] at h5
  constructor
  · rw [h1]; ring
  · rw [h5]; ring

/-- The two distances at conductor five. -/
theorem squares_five :
    square (1 : ZMod 5) = (5 - Real.sqrt 5) / 2 ∧
      square (2 : ZMod 5) = (5 + Real.sqrt 5) / 2 := by
  have h1 := square_angle (f := 5) 1
  have h2 := square_angle (f := 5) 2
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one] at h1 h2
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    Real.cos_pi_div_five] at h1
  rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_five] at h2
  constructor
  · rw [h1]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  · rw [h2]; ring

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
