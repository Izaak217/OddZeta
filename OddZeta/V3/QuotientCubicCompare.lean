module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicCompare · v3.0.0

The two extreme determinants are incompatible at every nonnegative
ratio y. No reality condition on the multiplier is used.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

/-- Two equally spaced nodes annihilate a linear polynomial only
with zero weights. -/
theorem pair_zero {a b z : ℂ} (he : a+b = 0) (hf : z*a+(z+2)*b = 0) :
    a = 0 ∧ b = 0 := by
  constructor
  · linear_combination ((z+2)/2) * he - (1/2) * hf
  · linear_combination (1/2) * hf - (z/2) * he

/-- Eliminate four monomial coefficients in the limiting system.
The residual coefficient is the quadratic interpolation error. -/
theorem eliminate {a b c d f u v z w : ℂ}
    (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0))
    (he : a+c+u*f = 0) (ho : b+d+v*f = 0)
    (he' : z*a+(z+2)*c = 0) (ho' : w*b+(w+2)*d = 0)
    (ht : u*z^2*a - v*w^2*b + u*(z+2)^2*c - v*(w+2)^2*d = 0) :
    z*(z+2)*u^2 = w*(w+2)*v^2 := by
  have hf : f ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at he ho
    obtain ⟨ha,hc⟩ := pair_zero he he'
    obtain ⟨hb,hd⟩ := pair_zero ho ho'
    exact hne ⟨ha,hb,hc,hd,h⟩
  apply mul_right_cancel₀ hf
  linear_combination (u*z*(z+2))*he - (v*w*(w+2))*ho -
    (u*(2*z+2))*he' + (v*(2*w+2))*ho' + ht

/-- A nonzero vector has at least one nonzero component. -/
theorem nonzero {x : Five} (hx : x ≠ 0) :
    ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0) := by
  rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
  apply hx
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- For an even starting exponent the first two columns with the same
parity have nodes z and z+2. -/
theorem even_error {D : Data} {k : ℕ} (hk : k%2 = 0) (y : ℂ)
    (he : (system D k y 1 0).det = 0) :
    (y+k)*(y+k+2)*D.u^2 = (y+k+1)*(y+k+3)*D.v^2 := by
  obtain ⟨x,hx,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h (i : Fin 5) := congrFun heq i
  have e₀ := h 0
  have e₁ := h 1
  have e₂ := h 2
  have e₃ := h 3
  have e₄ := h 4
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,system,pulse,hk,
    show (k+1)%2 ≠ 0 by omega, show (k+2)%2 = 0 by omega, show (k+3)%2 ≠ 0 by omega]
    at e₀ e₁ e₂ e₃ e₄
  rw [show y+k+3 = y+k+1+2 by ring]
  apply eliminate (nonzero hx)
  · linear_combination e₀
  · linear_combination e₁
  · linear_combination e₂
  · linear_combination e₃
  · linear_combination e₄

/-- At an odd starting exponent the two parities exchange positions. -/
theorem odd_error {D : Data} {k : ℕ} (hk : k%2 ≠ 0) (y : ℂ)
    (he : (system D k y 1 0).det = 0) :
    (y+k+1)*(y+k+3)*D.u^2 = (y+k)*(y+k+2)*D.v^2 := by
  obtain ⟨x,hx,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h (i : Fin 5) := congrFun heq i
  have e₀ := h 0
  have e₁ := h 1
  have e₂ := h 2
  have e₃ := h 3
  have e₄ := h 4
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,system,pulse,hk,
    show (k+1)%2 = 0 by omega, show (k+3)%2 = 0 by omega]
    at e₀ e₁ e₂ e₃ e₄
  have hn : ¬ (x 1 = 0 ∧ x 0 = 0 ∧ x 3 = 0 ∧ x 2 = 0 ∧ x 4 = 0) :=
    fun h₀ => nonzero hx ⟨h₀.2.1,h₀.1,h₀.2.2.2.1,h₀.2.2.1,h₀.2.2.2.2⟩
  rw [show y+k+3 = y+k+1+2 by ring]
  apply eliminate hn
  · linear_combination e₀
  · linear_combination e₁
  · linear_combination e₂
  · linear_combination e₃
  · linear_combination e₄


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
