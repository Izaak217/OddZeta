module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightBasic
public import OddZeta.V3.CharacterBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first Bernoulli function at nonzero circle arguments · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

open Character HurwitzZeta

variable {N : ℕ} [NeZero N]

/-- The complementary phase lies in the open right half-plane. This gives
the strict argument bound needed to subtract the two principal logarithms. -/
theorem complementary_arg {a : ZMod N} (ha : a ≠ 0) :
    |(Complex.log (1 - ZMod.stdAddChar a)).im| < Real.pi / 2 := by
  let z := ZMod.stdAddChar a
  have hn : z ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne ha
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hr : z.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm z).trans_eq hz) ?_
    intro he
    have hi := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,he,hz] at hi
    exact hn (Complex.ext he (show z.im = 0 by nlinarith))
  rw [Complex.log_im,Complex.abs_arg_lt_pi_div_two_iff]
  exact Or.inl (by rw [Complex.sub_re,Complex.one_re]; exact sub_pos.mpr hr)

/-- The argument chosen for the quotient of the two complementary phases. -/
def angle (a : ZMod N) : ℂ :=
  tau * (((a.val : ℝ) / N : ℝ) : ℂ) - Real.pi * Complex.I

/-- The shifted argument represents the negative of the phase. -/
theorem angle_exp (a : ZMod N) :
    Complex.exp (angle a) = -ZMod.stdAddChar a := by
  rw [angle,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg,div_one,
    ZMod.stdAddChar_apply,ZMod.toCircle_apply,tau,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast,← mul_div_assoc]

/-- No multiple of a full turn occurs in the principal logarithm of the quotient. -/
theorem angle_log {a : ZMod N} (ha : a ≠ 0) :
    Complex.log (-ZMod.stdAddChar a) = angle a := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hp : 0 < (a.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha)
  have hl : (a.val : ℝ) / N < 1 :=
    (div_lt_one hn).mpr (by exact_mod_cast ZMod.val_lt a)
  have hh : 0 < (a.val : ℝ) / N := div_pos hp hn
  simp only [ZMod.natCast_val] at hh hl
  rw [← angle_exp,Complex.log_exp]
  · norm_num [angle,tau,Complex.mul_im,Complex.mul_re]
    nlinarith [mul_pos Real.pi_pos hh]
  · norm_num [angle,tau,Complex.mul_im,Complex.mul_re]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hl)]

/-- The odd part of the unprojected weight-one value is the degree-one
Bernoulli polynomial multiplied by the full Tate period. -/
theorem sawtooth {a : ZMod N} (ha : a ≠ 0) :
    expZeta (ZMod.toAddCircle a) 1 - expZeta (ZMod.toAddCircle (-a)) 1 =
      tau * ((N : ℂ) - 2 * a.val) / (2 * (N : ℂ)) := by
  let z := ZMod.stdAddChar a
  have hn : z ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne ha
  have hz : z ≠ 0 := norm_pos_iff.mp ((show 0 < (1 : ℝ) by norm_num).trans_eq
    (show ‖z‖ = 1 from Circle.norm_coe _).symm)
  have ht : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hn).symm
  have he : (1 - z) / (1 - z⁻¹) = -z := by
    apply (div_eq_iff ht).mpr
    field_simp
    ring
  have h1 := abs_lt.mp (complementary_arg ha)
  have h2 := abs_lt.mp (complementary_arg (neg_ne_zero.mpr ha))
  rw [AddChar.map_neg_eq_inv] at h2
  have hs : Complex.log (1-z) - Complex.log (1-z⁻¹) = angle a := by
    rw [← angle_log ha]
    change _ = Complex.log (-z)
    have hv : Complex.exp (Complex.log (1-z) - Complex.log (1-z⁻¹)) = -z := by
      rw [Complex.exp_sub,Complex.exp_log (sub_ne_zero.mpr hn.symm),Complex.exp_log ht,he]
    rw [← hv,Complex.log_exp]
    · rw [Complex.sub_im]
      dsimp only [z]
      linarith
    · rw [Complex.sub_im]
      dsimp only [z]
      linarith
  rw [expZeta_one ha,expZeta_one (neg_ne_zero.mpr ha),AddChar.map_neg_eq_inv]
  change -Complex.log (1-z) - -Complex.log (1-z⁻¹) = _
  rw [show -Complex.log (1-z) - -Complex.log (1-z⁻¹) =
    -(Complex.log (1-z) - Complex.log (1-z⁻¹)) by ring,hs]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [angle,tau,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  field_simp
  ring

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
