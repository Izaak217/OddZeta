module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionIndices

/-! # Consecutive rotation intervals at both parities · v3.0.0

Both retained rotation lists have integer endpoints. We record
the exact intervals for use in the cardinality and pairing proofs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta (Slot index index_bounds)

variable {n : ℕ}

/-- Genus of the hyperelliptic model. -/
def genus (n : ℕ) := (n-1)/2

/-- The initial index retained on different endpoints. -/
def start (n : ℕ) := if Even n then 2 else 1

/-- The initial index retained on a diagonal. -/
def middle (n : ℕ) := if Even n then n/2 else 1

/-- The off-diagonal rotations at either parity. -/
def outer (r : Slot n) : Prop := Odd n ∨ 2 ≤ index r

/-- The diagonal rotations at either parity. -/
def inner (r : Slot n) : Prop :=
  (Odd n ∧ 2*index r < n) ∨ (Even n ∧ n ≤ 2*index r ∧ index r + 1 < n)

/-- Lower and upper endpoints of the off-diagonal list. -/
theorem outer_bounds (hn : 3 ≤ n) : 0 < start n ∧ start n + 2*genus n = n := by
  unfold start genus
  split
  · next h => obtain ⟨m,hm⟩ := h; omega
  · next h => obtain ⟨m,hm⟩ := Nat.not_even_iff_odd.mp h; omega

/-- Lower and upper endpoints of the diagonal list. -/
theorem inner_bounds (hn : 3 ≤ n) : 0 < middle n ∧ middle n + genus n ≤ n := by
  unfold middle genus
  split <;> omega

/-- All off-diagonal exponents are in a single interval of length twice the genus. -/
theorem outer_iff (hn : 3 ≤ n) (r : Slot n) :
    outer r ↔ start n ≤ index r ∧ index r < start n + 2*genus n := by
  have hr := index_bounds r
  rw [(outer_bounds hn).2, and_iff_left hr.2]
  unfold outer start
  by_cases he : Even n
  · simp [he,← Nat.not_even_iff_odd]
  · rw [ite_eq_right he]
    exact iff_of_true (Or.inl (Nat.not_even_iff_odd.mp he)) hr.1

/-- The diagonal exponents are consecutive and their number is the genus. -/
theorem inner_iff (r : Slot n) :
    inner r ↔ middle n ≤ index r ∧ index r < middle n + genus n := by
  have hr := index_bounds r
  unfold inner middle genus
  by_cases he : Even n
  · have ho := Nat.not_odd_iff_even.mpr he
    obtain ⟨m,hm⟩ := he
    simp only [ho,false_and,false_or,show Even n from ⟨m,hm⟩,true_and,ite_true]
    omega
  · obtain ⟨m,hm⟩ := Nat.not_even_iff_odd.mp he
    simp only [show Odd n from ⟨m,hm⟩,true_and,he,false_and,or_false,ite_false]
    omega

end OddZeta.V3.LevelMotion

#lint+ docBlameThm
