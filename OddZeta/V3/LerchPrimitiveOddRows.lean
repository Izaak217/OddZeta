module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitivePrime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite positive-sign symmetries on odd and paired conductor rows · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset


open ZMod Damping


/-- The row has enough fixed positive-sign transformations to eliminate
the complete prime conductor block. -/
def PrimeRow (p e M m : ℕ) : Prop :=
  m.Prime ∧ e.Coprime (2 * M) ∧ (2 * e).Coprime m ∧
    ∀ j : ZMod m, j ≠ 0 → ∃ d : ℕ, (d : ZMod m) = j ∧ Fixed p e (2 * M) d

/-- The odd and mixed rows to which the transitivity argument applies.
Here M is the undoubled least common conductor. -/
abbrev OddRows (p e M m : ℕ) : Prop :=
  (p = 2 ∧ e = 7 ∧ M = 3 ∧ m = 3) ∨
  (p = 2 ∧ e = 31 ∧ M = 5 ∧ m = 5) ∨
  (p = 3 ∧ e = 13 ∧ M = 3 ∧ m = 3) ∨
  (p = 2 ∧ e = 35 ∧ M = 12 ∧ m = 3) ∨
  (p = 2 ∧ e = 119 ∧ M = 24 ∧ m = 3) ∨
  (p = 2 ∧ e = 287 ∧ M = 60 ∧ m = 3)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- Each multiplier is an ordinary natural integer. Its quadratic
sign, the congruences and the high-gcd residues are checked together. -/
theorem odd_table {p e M m : ℕ} (h : OddRows p e M m) : PrimeRow p e M m := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩
  · let f : ZMod 3 → ℕ := fun j => if j.val = 1 then 1 else 113
    have ht : ∀ j : ZMod 3, j ≠ 0 → (f j : ZMod 3) = j ∧ Fixed 2 7 (2 * 3) (f j) := by
      unfold f
      decide +kernel
    exact ⟨by decide, by decide, by decide, fun j hj => ⟨f j,ht j hj⟩⟩
  · let f : ZMod 5 → ℕ := fun j => if j.val = 1 then 1 else if j.val = 2 then 497 else if j.val = 3 then 993 else 249
    have ht : ∀ j : ZMod 5, j ≠ 0 → (f j : ZMod 5) = j ∧ Fixed 2 31 (2 * 5) (f j) := by
      unfold f
      decide +kernel
    exact ⟨by decide, by decide, by decide, fun j hj => ⟨f j,ht j hj⟩⟩
  · let f : ZMod 3 → ℕ := fun j => if j.val = 1 then 1 else 131
    have ht : ∀ j : ZMod 3, j ≠ 0 → (f j : ZMod 3) = j ∧ Fixed 3 13 (2 * 3) (f j) := by
      unfold f
      decide +kernel
    exact ⟨by decide, by decide, by decide, fun j hj => ⟨f j,ht j hj⟩⟩
  · let f : ZMod 3 → ℕ := fun j => if j.val = 1 then 1 else 281
    have ht : ∀ j : ZMod 3, j ≠ 0 → (f j : ZMod 3) = j ∧ Fixed 2 35 (2 * 12) (f j) := by
      unfold f
      decide +kernel
    exact ⟨by decide, by decide, by decide, fun j hj => ⟨f j,ht j hj⟩⟩
  · let f : ZMod 3 → ℕ := fun j => if j.val = 1 then 1 else 3809
    have ht : ∀ j : ZMod 3, j ≠ 0 → (f j : ZMod 3) = j ∧ Fixed 2 119 (2 * 24) (f j) := by
      unfold f
      decide +kernel
    exact ⟨by decide, by decide, by decide, fun j hj => ⟨f j,ht j hj⟩⟩
  · let f : ZMod 3 → ℕ := fun j => if j.val = 1 then 1 else 22961
    have ht : ∀ j : ZMod 3, j ≠ 0 → (f j : ZMod 3) = j ∧ Fixed 2 287 (2 * 60) (f j) := by
      unfold f
      decide +kernel
    exact ⟨by decide, by decide, by decide, fun j hj => ⟨f j,ht j hj⟩⟩

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
