module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientAngles
public import OddZeta.V3.QuotientTwoChoices
public import OddZeta.V3.QuotientSpacing
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientLead · v3.0.0

Translate the leading circle functional and rescale the free columns.
The two angular components correspond to beta and normalized eta.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {s h b : ℕ}

/-- Initial circle functional using only the two highest moment indices. -/
def direction (hs : 0 < s) (q : ℚ) : (Coord s → ℚ) →ₗ[ℚ] ℚ :=
  project ℚ (first hs) + q • project ℚ (1, ⟨s-1, by omega⟩)

/-- Coordinates in the unscaled translated row. -/
theorem direction_move (hs : 0 < s) (q : ℚ) (N : ℕ) (v : Coord s → ℚ) :
    direction hs q (move s N v) = ∑ p : Fin s, bin ℚ N (s-1) p.val *
      (axisA q N * v (0,p) + axisB q N * v (1,p)) := by
  change move s N v (0, ⟨s-1, by omega⟩) +
    q * move s N v (1, ⟨s-1, by omega⟩) = _
  rw [move_apply, move_apply, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hn : N%2 = 0
  · simp only [phase, turn, axisA, axisB, hn, ite_true, true_or]
    ring
  simp only [phase, turn, axisA, axisB, hn, ite_false, false_or, Fin.val_one,
    Fin.val_zero, one_ne_zero, ite_true, show (1:Fin 2)+1 = 0 by decide, zero_add]
  ring

/-- Normalize the polynomial powers by the physical scale b+h. The involution
p ↦ p.rev identifies power k−1 with moment index s−k. -/
def scaled (b h : ℕ) (v : Coord s → ℚ) : Vector s ℝ :=
  fun i => ((s-1).choose i.2.rev.val : ℝ) *
    (-(((b+h : ℕ) : ℝ))) ^ i.2.val * (v (i.1, i.2.rev) : ℝ)

/-- The normalized power recovers the original unscaled binomial coefficient. -/
theorem scaled_power (b : ℕ) (hh : 0 < h) (v : Coord s → ℚ) (p : Fin s)
    (t : Fin 2) (j : ℕ) :
    scaled b h v (t,p) * (pos (spacing b h) j) ^ p.val =
      (bin ℚ (b+j*h) (s-1) p.rev.val : ℝ) * (v (t,p.rev) : ℝ) := by
  have hp : s - 1 - p.rev.val = p.val := by rw [Fin.val_rev]; omega
  have hs : (((b+h : ℕ) : ℝ)) ≠ 0 := by positivity
  have he : -(((b+h : ℕ) : ℝ)) * pos (spacing b h) j = -(((b+j*h : ℕ) : ℝ)) := by
    unfold pos spacing scale
    push_cast at hs ⊢
    field_simp
    ring
  dsimp only [scaled, bin]
  rw [hp, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_natCast,
    ← he, mul_pow]
  ring

/-- The leading functional is a projected normalized polynomial at the
actual sampling position. -/
theorem direction_poly (hs : 0 < s) (q : ℚ) (b : ℕ) (hh : 0 < h)
    (v : Coord s → ℚ) (j : ℕ) :
    (direction hs q (move s (b+j*h) v) : ℝ) =
      (poly (axisA q (b+j*h)) (axisB q (b+j*h)) (scaled b h v)).eval (pos (spacing b h) j) := by
  rw [direction_move, Rat.cast_sum, eval_poly]
  symm
  apply sum_bijective Fin.rev Fin.rev_bijective (fun _ => by simp)
  intro p _
  rw [part, add_mul, mul_assoc, mul_assoc, scaled_power b hh, scaled_power b hh]
  push_cast
  ring

/-- Rescaling preserves every nonzero input. -/
theorem scaled_ne (b : ℕ) (hh : 0 < h) {v : Coord s → ℚ} (hv : v ≠ 0) :
    scaled b h v ≠ 0 := by
  intro he
  apply hv
  funext ⟨t,p⟩
  have hc : 0 < (s-1).choose p.val := Nat.choose_pos (by omega)
  have hs : (0 : ℝ) < ((b+h : ℕ) : ℝ) := by positivity
  have hw := congrFun he (t,p.rev)
  simp only [scaled, Fin.rev_rev, Pi.zero_apply] at hw
  exact_mod_cast (mul_eq_zero.mp hw).resolve_left
    (mul_ne_zero (by positivity) (pow_ne_zero _ (neg_ne_zero.mpr hs.ne')))


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
