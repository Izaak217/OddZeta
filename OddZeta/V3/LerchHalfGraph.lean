module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchMarked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The corrected cubic graph at one half and its exact transformation law · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Half

open Finset
open scoped Classical

variable {K : Type} [Field K]

/-- The residual of the quadratic equation on the unit hyperplane. -/
def quad (l q : K) : K := q + l ^ 2 / 2

/-- The residual of the cubic equation, retaining its zeta coordinate. -/
def cube (l z r : K) : K := r - l ^ 3 / 6 - 7 / 8 * z

/-- Right translation of the second column in the marked block. -/
def moveTwo (t b l q : K) : K := -b ^ 2 / 2 - t * b * l + t ^ 2 * q

/-- Right translation of the third column in the marked block. -/
def moveThree (t b c l q r : K) : K :=
  b ^ 3 / 6 + 7 / 8 * c + t * b ^ 2 / 2 * l - t ^ 2 * b * q + t ^ 3 * r

/-- These coordinates come from the previously defined marked action,
including its signs and the factor 7/8. -/
theorem row_moved (t b c l q r : K) (x : Fin 4 → K) :
    act t b c x 0 + l * act t b c x 1 + q * act t b c x 2 + r * act t b c x 3 =
      x 0 + (b+t*l) * x 1 + moveTwo t b l q * x 2 + moveThree t b c l q r * x 3 := by
  simp only [act,Matrix.cons_val_zero,Matrix.cons_val_one,moveTwo,moveThree]
  change x 0 + b * x 1 - b ^ 2 / 2 * x 2 + (b ^ 3 / 6 + 7 / 8 * c) * x 3 +
    l * (t * x 1 - t * b * x 2 + t * b ^ 2 / 2 * x 3) +
    q * (t ^ 2 * x 2 - t ^ 2 * b * x 3) + r * (t ^ 3 * x 3) = _
  ring

variable [CharZero K]

/-- The second residual transforms by the square of the Tate multiplier. -/
theorem quad_moved (t b l q : K) :
    quad (b+t*l) (moveTwo t b l q) = t ^ 2 * quad l q := by
  unfold quad moveTwo
  ring

/-- The cubic residual transforms triangularly with the second. -/
theorem cube_moved (t b c l z q r : K) :
    cube (b+t*l) (c+t^3*z) (moveThree t b c l q r) =
      t ^ 3 * cube l z r - t ^ 2 * b * quad l q := by
  unfold cube moveThree quad
  ring

/-- The graph is preserved in both directions for every nonzero multiplier. -/
theorem graph_iff (t b c l z q r : K) (ht : t ≠ 0) :
    (quad (b+t*l) (moveTwo t b l q) = 0 ∧
      cube (b+t*l) (c+t^3*z) (moveThree t b c l q r) = 0) ↔
    (quad l q = 0 ∧ cube l z r = 0) := by
  rw [quad_moved,cube_moved,mul_eq_zero,or_iff_right (pow_ne_zero 2 ht)]
  refine and_congr_right fun h ↦ ?_
  rw [h,mul_zero,sub_zero,mul_eq_zero,or_iff_right (pow_ne_zero 3 ht)]

/-- The numerical periods belong to this graph after exactly the
1/48 Betti row correction, with no arithmetic assumptions. -/
theorem analytic_graph :
    quad (Real.log 2 : ℂ) (li (2 : ℂ)⁻¹ 2 + tau ^ 2 / 48) = 0 ∧
      cube (Real.log 2 : ℂ) (riemannZeta 3)
        (li (2 : ℂ)⁻¹ 3 + tau ^ 2 * (-(Real.log 2 : ℂ)) / 48) = 0 := by
  rw [quad,cube,two,three]
  constructor <;> ring

end OddZeta.V3.Lerch.Half
end

#lint+ docBlameThm
