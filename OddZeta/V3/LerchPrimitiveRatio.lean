module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact lower bound from the complementary sign orbit · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m A B u d : ℕ} {q : Nat.Primes}

/-- The complementary orbit only needs a norm bound by the product
of the elementary triangle inequalities over its conjugates. -/
theorem split_ratio (hm : 0 < m) (hq : 5 ≤ q.val) (hd : q.val ∣ m)
    (ht : A * B = cyclo q m) (hb : (B : ℝ) ≤ (Real.sqrt q.val + 1) ^ m.totient)
    (hu : 0 < u) (hr : (Real.sqrt q.val + 1) * u ≤ (q.val : ℝ) * d) :
    3 * q.val * u ^ m.totient < 4 * strip m A * m * d ^ m.totient := by
  have hp := cyclo_three hq hm
  rw [← ht] at hp
  have hratio : B * u ^ m.totient ≤ q.val ^ m.totient * d ^ m.totient := by
    have hx : (B : ℝ) * (u : ℝ) ^ m.totient ≤
        (q.val : ℝ) ^ m.totient * (d : ℝ) ^ m.totient := by
      calc
        _ ≤ (Real.sqrt q.val + 1) ^ m.totient * (u : ℝ) ^ m.totient :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ _ := by rw [← mul_pow, ← mul_pow]; gcongr
    exact_mod_cast hx
  have ha : A ∣ cyclo q m := ⟨B,ht.symm⟩
  have hsmall : 3 * u ^ m.totient < 4 * A * d ^ m.totient := by
    apply Nat.lt_of_mul_lt_mul_left (a := q.val ^ m.totient)
    calc
      _ = 3 * q.val ^ m.totient * u ^ m.totient := by ring
      _ < 4 * (A * B) * u ^ m.totient := Nat.mul_lt_mul_of_pos_right hp (pow_pos hu _)
      _ = 4 * A * (B * u ^ m.totient) := by ring
      _ ≤ 4 * A * (q.val ^ m.totient * d ^ m.totient) := Nat.mul_le_mul_left _ hratio
      _ = _ := by ring
  calc
    _ = q.val * (3 * u ^ m.totient) := by ring
    _ < q.val * (4 * A * d ^ m.totient) := Nat.mul_lt_mul_of_pos_left hsmall q.property.pos
    _ = 4 * (q.val * A) * d ^ m.totient := by ring
    _ ≤ _ := by
      rw [mul_assoc 4 (strip m A)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (split_strip hm hd ha))

/-- The two rational comparisons needed for the split table, proved
without any approximate evaluations of the radical. -/
theorem split_factor (hm : Odd m) (hd : q.val ∣ m) (hp : q.val = 5 ∨ 13 ≤ q.val)
    (ht : A * B = cyclo q m) (hb : (B : ℝ) ≤ (Real.sqrt q.val + 1) ^ m.totient) :
    SplitFactor q m (strip m A) := by
  have hp₀ : 0 < m := hm.pos
  have hr : Real.sqrt q.val ^ 2 = (q.val : ℝ) := Real.sq_sqrt (by positivity)
  refine ⟨hm,hd,?_⟩
  rcases hp with h | h
  · left
    refine ⟨h,?_⟩
    have ht' := split_ratio (u := 3) (d := 2) hp₀ (by omega) hd ht hb (by decide) (by
      rw [h] at hr ⊢
      push_cast at hr ⊢
      nlinarith [Real.sqrt_nonneg 5])
    rw [h] at ht'
    exact ht'
  · right
    refine ⟨h,?_⟩
    have hq : (13 : ℝ) ≤ q.val := by exact_mod_cast h
    have ht' := split_ratio (u := 2) (d := 1) hp₀ (by omega) hd ht hb (by decide) (by
      push_cast
      nlinarith [sq_nonneg (Real.sqrt q.val - 2)])
    rw [one_pow,mul_one] at ht'
    exact ht'

/-- A complementary pair of orbit integers supplies a genuine divisor
at each of its two sign orbits. -/
theorem split_divisor (hm : 3 ≤ m) (ho : Odd m) (hd : q.val ∣ m)
    (hp : q.val = 5 ∨ 13 ≤ q.val) (ht : A * B = cyclo q m)
    (hb : (B : ℝ) ≤ (Real.sqrt q.val + 1) ^ m.totient) :
    Divisor q m (strip m A) :=
  strip_divisor ho.pos (Or.inl ho) ⟨B,ht.symm⟩ ((split_factor ho hd hp ht hb).nontrivial hm)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
