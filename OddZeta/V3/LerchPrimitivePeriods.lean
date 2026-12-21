module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveShort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite arithmetic of the residual real-prime period table · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset


open ZMod Damping


/-- The exact factor in the short range, zero outside the list. -/
def amount : ℕ → ℕ → ℕ
  | 2, 3 => 7
  | 2, 4 => 5
  | 2, 5 => 31
  | 2, 8 => 17
  | 2, 12 => 13
  | 2, 20 => 41
  | 3, 3 => 13
  | 3, 4 => 5
  | 3, 8 => 41
  | 5, 4 => 13
  | 5, 5 => 11
  | _, _ => 0

/-- Combine the full-orbit list with the single possible split case. -/
theorem amount_eq {p m n : ℕ}
    (h : FullList p m n ∨ (p = 5 ∧ m = 5 ∧ n = 11)) :
    p < 6 ∧ m < 21 ∧ n = amount p m := by
  rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩
  · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · decide
  · decide

/-- A pair must have the indicated shape, with 3 the smaller member. -/
abbrev Paired (p a b : ℕ) : Prop :=
  p = 2 ∧ a = 3 ∧ (b = 4 ∨ b = 8 ∨ b = 20)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- All pair tests, including the least common multiple rather than
the product of two orders. -/
theorem pair_table : ∀ p : Fin 6, ∀ a : Fin 21, 0 < amount p.val a.val →
    ∀ b : Fin 21, a.val < b.val → 0 < amount p.val b.val → ¬a.val ∣ b.val →
      Short p.val (Nat.lcm a.val b.val) (amount p.val a.val * amount p.val b.val) →
        Paired p.val a.val b.val := by
  unfold Short Paired
  decide +kernel

/-- Exact residual periods for one maximal order. -/
abbrev Single (p m e : ℕ) : Prop :=
  (p = 2 ∧ ((m = 3 ∧ e = 7) ∨ (m = 4 ∧ (e = 5 ∨ e = 15)) ∨ (m = 5 ∧ e = 31) ∨
    (m = 8 ∧ e = 17) ∨ (m = 12 ∧ (e = 13 ∨ e = 65)) ∨
    (m = 20 ∧ (e = 41 ∨ e = 123)))) ∨
  (p = 3 ∧ ((m = 3 ∧ e = 13) ∨ (m = 4 ∧ (e = 5 ∨ e = 15)) ∨ (m = 8 ∧ e = 41))) ∨
  (p = 5 ∧ ((m = 4 ∧ e = 13) ∨ (m = 5 ∧ e = 11)))

/-- Exact residual periods for a pair of maximal orders. -/
abbrev Double (b e : ℕ) : Prop :=
  (b = 4 ∧ e = 35) ∨ (b = 8 ∧ e = 119) ∨ (b = 20 ∧ e = 287)

/-- The cutoff tested at a specified divisor of the doubled level. -/
abbrev AtDivisor (p M e g : ℕ) : Prop :=
  0 < g ∧ g ∣ 2 * M ∧ g.Coprime e ∧ 8 * e < 25 * g ∧ (3 ≤ p → 3 * e < 8 * g)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
/-- All single-order multiples satisfying the exact divisor cutoff. -/
theorem single_table : ∀ p : Fin 6, ∀ m : Fin 21, 0 < amount p.val m.val →
    ∀ k : Fin 7, 0 < k.val → ∀ g : Fin 41,
      AtDivisor p.val m.val (amount p.val m.val * k.val) g.val →
        Single p.val m.val (amount p.val m.val * k.val) := by
  unfold AtDivisor Single
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
/-- All two-order multiples satisfying the exact divisor cutoff. -/
theorem double_table : ∀ b : Fin 21, b.val = 4 ∨ b.val = 8 ∨ b.val = 20 →
    ∀ k : Fin 7, 0 < k.val → ∀ g : Fin 121,
      AtDivisor 2 (3 * b.val) (7 * amount 2 b.val * k.val) g.val →
        Double b.val (7 * amount 2 b.val * k.val) := by
  unfold AtDivisor Double
  decide +kernel


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
