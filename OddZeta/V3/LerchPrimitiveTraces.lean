module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Quadratic sign identities in the three residual cyclotomic fields · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary

variable {N : ℕ} [NeZero N]

/-- A cyclotomic automorphism specified at the level N. -/
def Multiplier (σ : Gamma) (N d : ℕ) [NeZero N] : Prop :=
  ∀ i : ZMod N, σ (ph i) = ph (i * (d : ZMod N))

/-- Additive indexing multiplies the algebraic phases. -/
theorem ph_add (i j : ZMod N) : ph (i + j) = ph i * ph j :=
  Subtype.ext (AddChar.map_add_eq_mul _ _ _)

/-- The zero angle represents one. -/
theorem ph_zero (N : ℕ) [NeZero N] : ph (0 : ZMod N) = 1 :=
  Subtype.ext (AddChar.map_zero_eq_one _)

/-- The nonzero half-turn represents minus one. -/
theorem ph_half (i : ZMod N) (hn : i ≠ 0) (h : i + i = 0) : ph i = -1 := by
  have hs : ph i ^ 2 = 1 := by rw [sq, ← ph_add, h, ph_zero]
  exact (sq_eq_one_iff.mp hs).resolve_left (fun he => hn (ph_injective (he.trans (ph_zero _).symm)))

/-- Shifting a phase by a half-turn negates it. -/
theorem ph_sign (h : ZMod N) (hh : h ≠ 0) (h₂ : h + h = 0) (i : ZMod N) :
    ph (i + h) = -ph i := by rw [ph_add, ph_half h hh h₂, mul_neg_one]

/-- A primitive cube root has trace minus one. -/
theorem ph_three (a : ZMod N) (hne : a ≠ 0) (h : a + a + a = 0) :
    ph a + ph (a + a) = -1 := by
  have hn : ph a ≠ 1 := fun he => hne (ph_injective (he.trans (ph_zero _).symm))
  have ht : ph a ^ 3 = 1 := by rw [pow_succ, sq, ← ph_add, ← ph_add, h, ph_zero]
  rw [ph_add]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
  linear_combination ht

/-- The cyclotomic trace giving a square root of two. -/
def y₂ : AlgNumbers := ph (1 : ZMod 8) + ph (7 : ZMod 8)

/-- The cyclotomic trace giving a square root of three. -/
def y₃ : AlgNumbers := ph (1 : ZMod 12) + ph (11 : ZMod 12)

/-- The quadratic sum giving a square root of five. -/
def y₅ : AlgNumbers := 1 + 2 * (ph (1 : ZMod 5) + ph (4 : ZMod 5))

/-- The quadratic relations take place in the algebraic coefficient field. -/
theorem sq_two : y₂ ^ 2 = 2 := by
  have h : ph (6 : ZMod 8) = -ph (2 : ZMod 8) := ph_sign (4 : ZMod 8) (by decide) (by decide) 2
  rw [y₂, add_sq, sq, sq, ← ph_add, ← ph_add, mul_assoc, ← ph_add]
  change ph (2 : ZMod 8) + 2 * ph (0 : ZMod 8) + ph (6 : ZMod 8) = 2
  rw [ph_zero, h]
  ring

/-- The quadratic relation for the twelfth roots. -/
theorem sq_three : y₃ ^ 2 = 3 := by
  have h₁ : ph (2 : ZMod 12) = -ph (8 : ZMod 12) := ph_sign (6 : ZMod 12) (by decide) (by decide) 8
  have h₂ : ph (10 : ZMod 12) = -ph (4 : ZMod 12) := ph_sign (6 : ZMod 12) (by decide) (by decide) 4
  have ht : ph (4 : ZMod 12) + ph (8 : ZMod 12) = -1 := ph_three (4 : ZMod 12) (by decide) (by decide)
  rw [y₃, add_sq, sq, sq, ← ph_add, ← ph_add, mul_assoc, ← ph_add]
  change ph (2 : ZMod 12) + 2 * ph (0 : ZMod 12) + ph (10 : ZMod 12) = 3
  rw [ph_zero, h₁, h₂]
  linear_combination -ht

/-- The two nonconstant real trace terms at level five add to minus one. -/
theorem five_sum :
    ph (1 : ZMod 5) + ph (2 : ZMod 5) + ph (3 : ZMod 5) + ph (4 : ZMod 5) = -1 := by
  let z := ph (1 : ZMod 5)
  have hn : z ≠ 1 := fun he => (by decide : (1 : ZMod 5) ≠ 0)
    (ph_injective (he.trans (ph_zero _).symm))
  have hp : z ^ 5 = 1 := ph_pow _
  have h : z + z ^ 2 + z ^ 3 + z ^ 4 = -1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
    linear_combination hp
  have he (n : ℕ) : z ^ n = ph (n : ZMod 5) := by
    apply Subtype.ext
    change stdAddChar (1 : ZMod 5) ^ n = _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    rfl
  rw [he 2, he 3, he 4] at h
  exact h

/-- The quadratic relation for the fifth roots. -/
theorem sq_five : y₅ ^ 2 = 5 := by
  have h₁ : ph (1 : ZMod 5) ^ 2 = ph (2 : ZMod 5) := by rw [sq, ← ph_add]; rfl
  have h₂ : ph (4 : ZMod 5) ^ 2 = ph (3 : ZMod 5) := by rw [sq, ← ph_add]; rfl
  have h₃ : ph (1 : ZMod 5) * ph (4 : ZMod 5) = 1 := by rw [← ph_add]; exact ph_zero _
  rw [y₅]
  linear_combination 4 * h₁ + 4 * h₂ + 8 * h₃ + 4 * five_sum


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
