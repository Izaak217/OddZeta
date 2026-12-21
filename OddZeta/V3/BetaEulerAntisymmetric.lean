module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSplit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerAntisymmetric · v3.0.0

The antisymmetric mixed rate is a polynomial kernel multiplied
by the two regular reciprocal ordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Rational cancellation for opposite rotations. -/
theorem rational_difference {a b d e : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (r p : ℂ) :
    (r*d+e*(b-a))/(a*d^2) -
      (p*(-d/e)+e⁻¹*(a-b))/(b*(-d/e)^2) =
      ((r*b+e*(p*a))*d+e*(b^2-a^2))/(a*b*d^2) := by
  field_simp
  ring

/-- Opposite displacement as a multiple of the original one. -/
theorem flip (k : Slot q) (s t : ℝ) :
    (t:ℂ)-root (opposite k)*s = -((s:ℂ)-root k*t)/root k := by
  rw [root_opposite]
  have hr := root_ne_zero k
  field_simp
  ring

/-- Polynomial version of the square-root derivative. -/
theorem rate_mul (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) :
    (rate q x:ℂ)*Y q x = -(q:ℂ)/2*(x:ℂ)^(q-1) := by
  have h : rate q x * Y q x = -(q:ℝ)/2*x^(q-1) := by
    have hp := Y_pos hq hx
    unfold rate
    field_simp
  rw [← Complex.ofReal_mul,h]
  push_cast
  rfl

/-- The rotational factors cancel against the penultimate power. -/
theorem penultimate (k : Slot q) (t : ℝ) :
    root k*(root k*t)^(q-1) = (t:ℂ)^(q-1) := by
  rw [mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel (level_pos k),root_pow,one_mul]

/-- The numerator is a multiple of the finite geometric-polynomial difference. -/
theorem numerator (k : Slot q) (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    ((rate q t:ℂ)*Y q t+root k*((rate q s:ℂ)*Y q s))*((s:ℂ)-root k*t) +
      root k*((Y q t:ℂ)^2-(Y q s:ℂ)^2) =
    root k*(((s:ℂ)-root k*t)^2*((left q (root k*t) s-right q (root k*t) s)/2)) := by
  have he : (Y q t:ℂ)^2-(Y q s:ℂ)^2 = (s:ℂ)^q-(t:ℂ)^q := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,
      Y_sq (level_pos k) ht,Y_sq (level_pos k) hs]
    push_cast
    ring
  rw [he,rate_mul (level_pos k) ht,rate_mul (level_pos k) hs,geo_mixed,
    mul_pow (root k) (t:ℂ) q,root_pow]
  linear_combination (q:ℂ)/2*((s:ℂ)-root k*t) * penultimate k t

/-- Only the positive ordinates remain in the denominator. -/
theorem mixed_difference (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    mixed k s t - mixed (opposite k) t s =
      root k*((left q (root k*t) s-right q (root k*t) s)/2) /
        ((Y q s:ℂ)*Y q t) := by
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have h₁ := Complex.ofReal_ne_zero.mpr (Y_pos (level_pos k) hs').ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Y_pos (level_pos k) ht').ne'
  have hd := no_pole k hs.1.le ht.1
  rw [mixed_eq k hs ht,mixed_eq (opposite k) ht hs,flip k,root_opposite,
    rational_difference h₁ h₂ hd,numerator k hs' ht']
  rw [mul_left_comm (root k) (((s:ℂ)-root k*t)^2),mul_comm ((Y q s:ℂ)*Y q t),
    mul_div_mul_left _ _ (pow_ne_zero _ hd)]


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
