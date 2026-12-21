module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientLead
public import OddZeta.V3.QuotientRotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSweep · v3.0.0

The two real parity blocks are the actual rational sample functionals
on the rescaled vectors. Signs are recorded before passing to norms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {s n h b : ℕ}

/-- The rational filtered circle row at an arbitrary offset. -/
def sweep (hs : 0 < s) (q : ℚ) (P : ℕ → ℚ[X]) (n b h j : ℕ) :
    (Coord s → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i ∈ range n, (P h).coeff i •
    (direction hs q).comp (move s (b+(j+i)*h))

/-- Transfer scalar multiples to the projected values. -/
theorem eval_scale {a b c d u z : ℝ} (ha : u*a = z*c) (hb : u*b = z*d)
    (v : Vector s ℝ) (x : ℝ) :
    u * (poly a b v).eval x = z * (poly c d v).eval x := by
  rw [eval_poly, eval_poly, mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [part, part]
  linear_combination (v (0,p) * x ^ p.val) * ha + (v (1,p) * x ^ p.val) * hb

/-- Even sample indices give the first block, with a common sign. -/
theorem sweep_even (hs : 0 < s) (q : ℚ) (P : ℕ → ℚ[X]) (n b : ℕ) (hh : 0 < h)
    (v : Coord s → ℚ) (j : ℕ) :
    (sweep hs q P n b h (2*j) v : ℝ) =
      (-1)^(j*h) * block n (tapA P q b h) (tapB P q b h)
        (scaled b h v) (spacing b h) (2*j) := by
  rw [sweep, LinearMap.sum_apply, Rat.cast_sum, block, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Rat.cast_mul,
    direction_poly hs q b hh]
  apply eval_scale
  · rw [show b + (2*j+i)*h = b+i*h+2*(j*h) by ring, (axes_even q _ _).1, tapA]
    push_cast
    ring
  rw [show b + (2*j+i)*h = b+i*h+2*(j*h) by ring, (axes_even q _ _).2, tapB]
  push_cast
  ring

/-- Odd sample indices give the quarter-rotated block, with a common sign. -/
theorem sweep_odd (hs : 0 < s) (q : ℚ) (P : ℕ → ℚ[X]) (n b : ℕ) (hh : Odd h)
    (v : Coord s → ℚ) (j : ℕ) :
    (sweep hs q P n b h (2*j+1) v : ℝ) =
      (-1)^(j*h+h/2) * block n (fun i => -tapB P q b h i) (tapA P q b h)
        (scaled b h v) (spacing b h) (2*j+1) := by
  rw [sweep, LinearMap.sum_apply, Rat.cast_sum, block, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Rat.cast_mul,
    direction_poly hs q b hh.pos]
  apply eval_scale
  · rw [show b + (2*j+1+i)*h = b+i*h+h+2*(j*h) by ring, (axes_even q _ _).1,
      (axes_odd hh q _).1, tapB, pow_add]
    push_cast
    ring
  rw [show b + (2*j+1+i)*h = b+i*h+h+2*(j*h) by ring, (axes_even q _ _).2,
    (axes_odd hh q _).2, tapA, pow_add]
  push_cast
  ring

/-- Homogeneity in the column vector allows normalization to the unit sphere. -/
theorem block_smul (n : ℕ) (A B : ℕ → ℝ) (v : Vector s ℝ) (t u : ℝ) (j : ℕ) :
    block n A B (t • v) u j = t * block n A B v u j := by
  rw [block, block, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_poly, eval_poly, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [part, part, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
