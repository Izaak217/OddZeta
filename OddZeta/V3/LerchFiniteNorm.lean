module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Tactic.NormNum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential separation of powers of a nontorsion element · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Lerch.Damping


open Finset
open scoped Classical

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A nonzero integral norm has modulus at least one. -/
theorem norm_one (x : 𝓞 K) (hx : x ≠ 0) :
    (1 : ℝ) ≤ ‖Algebra.norm ℚ (x : K)‖ := by
  rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

/-- A difference of two powers in the ring of integers. -/
theorem house_diff {m : ℕ} (hm : 0 < m) (a b : 𝓞 K) :
    house (((b^m - a^m : 𝓞 K) : K)) ≤ (house (b:K) + house (a:K)) ^ m := by
  change house (algebraMap (𝓞 K) K (b^m - a^m)) ≤ _
  rw [map_sub,map_pow,map_pow,sub_eq_add_neg]
  refine (house_add_le _ _).trans ?_
  have hn (x : K) : house (-x) = house x := by rw [house, map_neg,norm_neg]; rfl
  rw [hn, house_pow, house_pow]
  exact pow_add_pow_le (house_nonneg _) (house_nonneg _) hm.ne'

/-- One constant controls every complex conjugate of the fixed element. -/
theorem power_separation (x : K) (hx : ∀ m : ℕ, 0 < m → x^m ≠ 1) :
    ∃ D : ℕ, ∀ (σ : K →+* ℂ) (m : ℕ), 0 < m →
      (m:ℝ) ≤ ‖1 - σ x ^ m‖ * (2:ℝ) ^ (D*m) := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : (b : K) ≠ 0 := by
    exact fun hz => nonZeroDivisors.ne_zero hb (Subtype.ext hz)
  let d := Module.finrank ℚ K - 1
  let B := house (b : K)
  let A := B + house (a : K)
  have hb0 : 0 ≤ B := house_nonneg _
  have ha0 : 0 ≤ A := add_nonneg hb0 (house_nonneg _)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (B * A^d) (show (1:ℝ) < 2 by norm_num)
  refine ⟨L+1, fun σ m hm => ?_⟩
  let y : 𝓞 K := b^m - a^m
  have heq : (y : K) = (b:K)^m * (1-x^m) := by
    change algebraMap (𝓞 K) K (b^m - a^m) = _
    rw [map_sub,map_pow,map_pow,← hx',div_pow]
    change (b:K)^m - (a:K)^m = (b:K)^m * (1 - (a:K)^m / (b:K)^m)
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ hb')]
  have hy : y ≠ 0 := by
    have h : (y:K) ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (pow_ne_zero _ hb') (sub_ne_zero.mpr (hx _ hm).symm)
    intro h0
    exact h (by rw [h0];rfl)
  have bound : 1 ≤ ‖1 - σ x ^ m‖ * (2:ℝ) ^ (L*m) := by
    calc
      (1:ℝ) ≤ ‖Algebra.norm ℚ (y:K)‖ := norm_one y hy
      _ ≤ ‖σ (y:K)‖ * house (y:K) ^ d := norm_norm_le_norm_mul_house_pow _ σ
      _ ≤ (B^m * ‖1-σ x^m‖) * (A^m)^d := by
        apply mul_le_mul _ (pow_le_pow_left₀ (house_nonneg _) (house_diff hm a b) _)
          (pow_nonneg (house_nonneg _) _) (by positivity)
        rw [heq,map_mul,map_sub,map_one,map_pow,map_pow,norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_embedding_le_house _ σ) _) (norm_nonneg _)
      _ = ‖1-σ x^m‖ * (B * A^d)^m := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm m d]; ring
      _ ≤ _ := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL.le _) (norm_nonneg _)
  rw [Nat.add_mul, Nat.one_mul, pow_add, ← mul_assoc]
  have h₂ : (m : ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  exact h₂.trans (le_mul_of_one_le_left (by positivity) bound)

end OddZeta.V3.Lerch.Damping

#lint+ docBlameThm
