module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicMonomial · v3.0.0

Monomials translated by a step give alternating even and odd
columns. The same calculation applies at both ends of the filter.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Minor

variable {N h : ℕ} {D : Source ℂ} {b : ℂ} {χ : Bool → ℂ}

/-- Jet of a single monomial. -/
theorem monomial_jet (a : ℂ) (j n : ℕ) :
    jet a j (X^n) = (n:ℂ)^j * a^n := by
  rw [jet, LinearMap.comp_apply, theta_pow, map_smul, smul_eq_mul]
  change _ * (X^n : ℂ[X]).eval a = _
  rw [eval_pow,eval_X]

/-- The common amplitude from the fixed phases is always nonzero. -/
def amplitude (χ : Bool → ℂ) (b : ℂ) (p : ℕ) : ℂ :=
  2 * χ false * χ true * b^p

/-- A direct calculation at the two nodes, including the top projection. -/
theorem project_power (hc : χ false ≠ 0) (hχ : ∀ t, point D.a t ^ N = χ t)
    (hb : ∀ t, point D.a t ^ h = point b t) (p : ℕ) :
    project D χ (X^(N+h*p)) = amplitude χ b p •
      pulse (coordinates D χ hc) p (↑N + (h:ℂ)*p) := by
  have ht : D.a^N = χ true := hχ true
  have hf : (-D.a)^N = χ false := hχ false
  have ht' : D.a^h = b := hb true
  have hf' : (-D.a)^h = -b := hb false
  have hj (j : ℕ) : jet D.a j (X^(N+h*p)) =
      (↑N + (h:ℂ)*p)^j * (χ true * b^p) := by
    rw [monomial_jet, Nat.cast_add, Nat.cast_mul, pow_add, pow_mul, ht, ht']
  have hk (j : ℕ) : jet (-D.a) j (X^(N+h*p)) =
      (↑N + (h:ℂ)*p)^j * (χ false * (-b)^p) := by
    rw [monomial_jet, Nat.cast_add, Nat.cast_mul, pow_add, pow_mul, hf, hf']
  have he : ∀ j, symm D χ j (X^(N+h*p)) =
      if p%2 = 0 then amplitude χ b p * (↑N + (h:ℂ)*p)^j else 0 := by
    intro j
    simp only [symm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hj, hk, amplitude]
    split
    · rename_i hp
      rw [(Nat.even_iff.mpr hp).neg_pow]
      ring
    · rename_i hp
      rw [(Nat.odd_iff.mpr (by omega : p%2 = 1)).neg_pow]
      ring
  have ho : ∀ j, antisymm D χ j (X^(N+h*p)) =
      if p%2 = 0 then 0 else amplitude χ b p * (↑N + (h:ℂ)*p)^j := by
    intro j
    simp only [antisymm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hj, hk, amplitude]
    split
    · rename_i hp
      rw [(Nat.even_iff.mpr hp).neg_pow]
      ring
    · rename_i hp
      rw [(Nat.odd_iff.mpr (by omega : p%2 = 1)).neg_pow]
      ring
  rw [project_apply,he,he,he,ho,ho,ho]
  funext i
  by_cases hp : p%2 = 0 <;> fin_cases i <;> simp [pulse,coordinates,hp] <;> ring


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
