module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightPi
public import OddZeta.V3.GammaWeightLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Canonical common-level labels for rational nonpoles · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Arguments


variable {N : ℕ} [NeZero N] {x : ℚ}

/-- The unique numerator of a nonzero fractional part, lifted to level N.
For positive integers use a dummy label, always with exponent zero. -/
def label (hn : 2 ≤ N) (x : ℚ) (h : x.den ∣ N) : Num N :=
  if hd : x.den = 1 then last hn else
    let _ : NeZero x.den := ⟨x.den_ne_zero⟩
    inflate h (Classical.choose (frac hd))

/-- Evaluation of the common-level label as a rational fraction. -/
theorem label_fraction (hn : 2 ≤ N) (hd : x.den ≠ 1) (h : x.den ∣ N) :
    (label hn x h).val / (N : ℚ) = Int.fract x := by
  have : NeZero x.den := ⟨x.den_ne_zero⟩
  have ht : ((N/x.den : ℕ) : ℚ) * x.den = N := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel h]
  have hq : ((N/x.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos x.den)).ne'
  refine Eq.trans ?_ (Classical.choose_spec (frac hd)).symm
  rw [label,dite_eq_right hd]
  change ((N / x.den * (Classical.choose (frac hd)).val : ℕ) : ℚ) / N = _
  rw [Nat.cast_mul,← ht,mul_div_mul_left _ _ hq]

/-- The signed exponent of an integral argument is removed only after
its nonzero rational multiplier is retained. -/
def trim (x : ℚ) (e : ℤ) : ℤ := if x.den = 1 then 0 else e

/-- The odd Gamma symbol of a rational argument. Integers have zero weight. -/
def symbol (hn : 2 ≤ N) (x : ℚ) (h : x.den ∣ N) : (ZMod N)ˣ → ℚ :=
  if x.den = 1 then 0 else weight (label hn x h)

/-- Integer translation preserves the nonzero fractional Gamma period up
to a rational unit, also at negative nonintegral arguments. -/
theorem reduce_label (hn : 2 ≤ N) (hx : Nonpole x) (h : x.den ∣ N) :
    ∃ c : ℚ, c ≠ 0 ∧ Complex.Gamma (x : ℂ) = (c : ℂ) * gamma (label hn x h) ^ trim x 1 := by
  by_cases hd : x.den = 1
  · obtain ⟨c,hc,hv⟩ := integer hx hd
    exact ⟨c,hc,by rw [trim,ite_eq_left hd,zpow_zero,mul_one,hv]⟩
  have hl := label_fraction hn hd h
  have hy : 0 < Int.fract x := by
    rw [← hl]
    exact div_pos (by exact_mod_cast pos (label hn x h)) (by exact_mod_cast NeZero.pos N)
  obtain ⟨c,hc,hv⟩ := translate hx (positive_nonpole hy) ⌊x⌋ (Int.fract_add_floor x).symm
  rw [← hl,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at hv
  exact ⟨c,hc,by rw [trim,ite_eq_right hd,zpow_one,gamma,hv]⟩

end Arguments

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
