module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterProjection
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # The rational Tate correction at opposite arguments · v3.0.0

For the conductor formulation one can work directly with sign-projected
columns. This file also gives the change to the unprojected values and
identifies its rational coefficient by the Bernoulli Fourier series.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open HurwitzZeta

variable {m w : ℕ} [NeZero m]

/-- The complement of the noncritical sign is a Bernoulli polynomial
at every point of the closed interval. -/
theorem bernoulli_interval {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hw : 1 < w) :
    expZeta x w + (-1 : ℂ) ^ w * expZeta (-(x : UnitAddCircle)) w =
      -(tau ^ w) * ((Polynomial.bernoulli w).map (algebraMap ℚ ℂ)).eval (x : ℂ) /
        w.factorial := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' w
  · have hk : k ≠ 0 := by omega
    rw [expZeta, expZeta, cosZeta_neg, sinZeta_neg, Nat.cast_mul, Nat.cast_ofNat,
      cosZeta_two_mul_nat hk hx, tau, mul_pow _ Complex.I, pow_mul Complex.I, Complex.I_sq,
      pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow, pow_succ (-1 : ℂ)]
    ring
  · have hk : k ≠ 0 := by omega
    rw [expZeta, expZeta, cosZeta_neg, sinZeta_neg, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, sinZeta_two_mul_nat_add_one hk hx, tau, mul_pow _ Complex.I,
      pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq,
      pow_succ (-1 : ℂ) (2*k), pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow,
      pow_succ (-1 : ℂ)]
    ring

/-- The coefficient at a rational angle is computed in the rational
polynomial ring. -/
def bernoulliAt (w : ℕ) (a : ZMod m) : ℚ :=
  (Polynomial.bernoulli w).eval (a.val / (m : ℚ))

/-- Formula (8), including the common Tate period and the factorial. -/
theorem bernoulli_pair (a : ZMod m) (hw : 1 < w) :
    expZeta (ZMod.toAddCircle a) w + (-1 : ℂ) ^ w * expZeta (ZMod.toAddCircle (-a)) w =
      -(tau ^ w) * (bernoulliAt w a : ℂ) / w.factorial := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hx : (a.val / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by positivity, ((div_lt_one hm).mpr (by exact_mod_cast ZMod.val_lt a)).le⟩
  have he : ((a.val / (m : ℝ) : ℝ) : ℂ) =
      algebraMap ℚ ℂ (a.val / (m : ℚ)) := by
    rw [map_div₀, map_natCast, map_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  rw [map_neg, ZMod.toAddCircle_apply, bernoulli_interval hx hw, he,
    Polynomial.eval_map_apply, bernoulliAt]
  rfl

/-- Rational coefficient of the Tate period for the unpaired value. -/
def tateCorrection (w : ℕ) (a : ZMod m) : ℚ :=
  -bernoulliAt w a / (2 * (w.factorial : ℚ))

/-- The difference between a full period and its projected column is
the specified rational multiple, even at an endpoint. -/
theorem unproject (a : ZMod m) (hw : 1 < w) :
    expZeta (ZMod.toAddCircle a) w =
      projected w a + (tateCorrection w a : ℂ) * tau ^ w := by
  have h := bernoulli_pair a hw
  rw [show (-1 : ℂ) ^ w = -((-1 : ℂ) ^ (w-1)) by
    rw [← mul_neg_one ((-1 : ℂ) ^ (w-1)), ← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hw)]] at h
  rw [projected, tateCorrection, Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_natCast, div_mul_eq_div_div]
  linear_combination h / 2


end OddZeta.V3.Character

#lint+ docBlameThm

