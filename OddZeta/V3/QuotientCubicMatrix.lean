module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicMonomial
public import OddZeta.V3.QuotientDamping
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicMatrix · v3.0.0

The five columns at a single filter tap comprise four translated
monomials and the projected fixed target. Their entries have rational
polynomial dependence on the moving origin and step.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

/-- Matrix of the projected equations. The parameter ε is the scaling
in layers one and two of the right side. -/
def system (D : Data) (k : ℕ) (N h ε : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if j.val < 4 then
    pulse D (k+j.val) (N+h*↑(k+j.val)) i else
    ![D.u,D.v,ε*D.e,ε*D.o,ε^2*D.t] i

/-- The nonzero multipliers of the four monomials. The last column
has the same subset sign but no phase. -/
def weight (χ : Bool → ℂ) (b c : ℂ) (k : ℕ) (j : Fin 5) : ℂ :=
  if j.val < 4 then c * amplitude χ b (k+j.val) else c

/-- Contribution from one subset of factors of the filter. -/
def tap (D : Data) (χ : Bool → ℂ) (b c : ℂ) (k N h : ℕ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => weight χ b c k j * system D k N h 1 i j

/-- Every column multiplier of a tap is nonzero. -/
theorem tap_det {D : Data} {χ : Bool → ℂ} {b c : ℂ} {k N h : ℕ}
    (hc : c ≠ 0) (hχ : ∀ i, χ i ≠ 0) (hb : b ≠ 0)
    (he : (tap D χ b c k N h).det = 0) :
    (system D k N h 1).det = 0 := by
  rw [tap, Matrix.det_mul_row] at he
  apply (mul_eq_zero.mp he).resolve_left
  apply prod_ne_zero_iff.mpr
  intro j _
  unfold weight
  split
  · exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (hχ _)) (hχ _)) (pow_ne_zero _ hb))
  exact hc

variable {N h : ℕ → ℕ}

/-- Moving natural numbers may be viewed as complex scalar sequences. -/
theorem cast_moving (hn : Slow h (fun n => (N n : ℚ))) :
    Moving h (fun n => (N n : ℂ)) := by
  simpa only [Rat.smul_def, Rat.cast_natCast, mul_one] using Moving.term hn (1:ℂ)

/-- The entries of each monomial column have the required polynomial dependence. -/
theorem pulse_moving (hn : Slow h (fun n => (N n : ℚ))) (D : Data) (k : ℕ) (i : Fin 5) :
    Moving h (fun n => pulse D k (↑(N n) + (h n:ℂ)*k) i) := by
  have hm := (cast_moving hn).add
    (moving_mul (cast_moving (Slow.step h)) (Moving.const _ (k:ℂ)))
  have hsq := moving_mul hm hm
  by_cases hk : k%2 = 0 <;> fin_cases i <;>
    simp [pulse,hk,sq,-neg_mul] <;>
    first | exact Moving.const _ _ | exact hm | exact moving_mul (Moving.const _ _) hsq

/-- Each tap is a matrix of moving coefficients. -/
theorem tap_moving (hn : Slow h (fun n => (N n : ℚ))) (D : Data)
    (χ : Bool → ℂ) (b c : ℂ) (k : ℕ) (i j : Fin 5) :
    Moving h (fun n => tap D χ b c k (N n) (h n) i j) := by
  simp only [tap, Matrix.of_apply]
  apply moving_mul (Moving.const _ (weight χ b c k j))
  simp only [system,Matrix.of_apply]
  by_cases hj : j.val < 4
  · simp only [hj,ite_true]
    exact pulse_moving hn D _ _
  simp only [hj,ite_false]
  exact Moving.const _ _


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
