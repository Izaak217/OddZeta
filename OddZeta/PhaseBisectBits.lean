module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSignal
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectBits · v0.3.1

Elementary dyadic height bounds for the reduced rationals used in sign evaluations.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- A dyadic upper bound for the magnitude and reduced denominator together. -/
structure Short (k : ℕ) (x : ℚ) : Prop where
  /-- Magnitude bound. -/
  size : |x| ≤ 2^k
  /-- Denominator bound. -/
  den : x.den ≤ 2^k

namespace Short

variable {x y : ℚ} {k l : ℕ}

/-- Convert the dyadic bound to a bound on the absolute reduced numerator. -/
theorem num (hx : Short k x) : x.num.natAbs ≤ 2^(k+k) := by
  have h : |(x.num:ℚ)| ≤ 2^(k+k) := by
    rw [← Rat.mul_den_eq_num,abs_mul,abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den),pow_add]
    exact mul_le_mul hx.size (by exact_mod_cast hx.den) (Nat.cast_nonneg _) (by positivity)
  rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  exact_mod_cast h

/-- Weaken the exponent without changing the represented rational. -/
theorem mono (hx : Short k x) (h : k ≤ l) : Short l x :=
  ⟨hx.size.trans (pow_le_pow_right₀ (by norm_num) h),
    hx.den.trans (Nat.pow_le_pow_right (by decide) h)⟩

/-- A natural input has denominator one. -/
theorem nat {n : ℕ} (h : n ≤ 2^k) : Short k n := by
  exact ⟨by rw [abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast h,
    by rw [Rat.den_natCast];exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩

/-- An integer input has denominator one. -/
theorem int {n : ℤ} (h : |(n:ℚ)| ≤ 2^k) : Short k n := by
  exact ⟨h,by rw [Rat.den_intCast];exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩

/-- Coefficients a/q have no larger magnitude than the numerator
and no larger denominator than the supplied modulus. -/
theorem ratio {a : ℤ} {q : ℕ} (ha : |(a:ℚ)| ≤ 2^k)
    (hq : 0 < q) (hu : q ≤ 2^k) : Short k ((a:ℚ)/q) := by
  constructor
  · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q)]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans ha
  · have hd : ((a:ℚ)/q).den ∣ q := by
      have hd' := Rat.den_dvd a (q:ℤ)
      rw [Rat.divInt_eq_div,Int.cast_natCast] at hd'
      exact Int.natCast_dvd_natCast.mp hd'
    exact (Nat.le_of_dvd hq hd).trans hu

/-- A product adds the two exponents. -/
theorem mul (hx : Short k x) (hy : Short l y) : Short (k+l) (x*y) := by
  constructor
  · rw [abs_mul,pow_add]
    exact mul_le_mul hx.size hy.size (abs_nonneg _) (by positivity)
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd _ _)).trans
      (Nat.mul_le_mul hx.den hy.den)

/-- A sum costs at most one extra bit beyond the sum of the two exponents. -/
theorem add (hx : Short k x) (hy : Short l y) : Short (k+l+1) (x+y) := by
  constructor
  · have h₁ := (hx.mono (Nat.le_add_right k l)).size
    have h₂ := (hy.mono (Nat.le_add_left l k)).size
    rw [pow_succ]
    exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])
  · exact (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.add_den_dvd _ _)).trans
      ((Nat.mul_le_mul hx.den hy.den).trans (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

/-- A difference obeys the same bound as a sum. -/
theorem sub (hx : Short k x) (hy : Short l y) : Short (k+l+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add ⟨by rw [abs_neg];exact hy.size,by rw [Rat.neg_den];exact hy.den⟩

end Short

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
