module

import Batteries.Tactic.Lint
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSeek · v0.3.1

Executable bisection on half-open natural intervals with a certified depth bound.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- A Boolean predicate that can switch only from false to true on an interval. -/
def Rising (p : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i j : ℕ, lo ≤ i → i ≤ j → j < hi → p i = true → p j = true

/-- The cut is the first true argument, or the right endpoint when there is none. -/
structure Cut (p : ℕ → Bool) (lo hi k : ℕ) : Prop where
  /-- Lower endpoint bound. -/
  left : lo ≤ k
  /-- Upper endpoint bound. -/
  right : k ≤ hi
  /-- Complete membership test on the original interval. -/
  spec : ∀ i : ℕ, lo ≤ i → i < hi → (p i = true ↔ k ≤ i)

/-- Return the cut and the actual number of Boolean tests performed. -/
def seek (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | d+1, lo, hi =>
      if lo < hi then
        let m := (lo+hi)/2
        let r := if p m then seek p d lo m else seek p d (m+1) hi
        (r.1,r.2+1)
      else (lo,0)

/-- All recursive paths use at most the specified number of tests. -/
theorem seek_cost (p : ℕ → Bool) (d lo hi : ℕ) : (seek p d lo hi).2 ≤ d := by
  induction d generalizing lo hi with
  | zero => exact le_rfl
  | succ d ih =>
    rw [seek]
    by_cases h : lo < hi
    · simp only [ite_eq_left h]
      split <;> exact Nat.succ_le_succ (ih _ _)
    · simp only [ite_eq_right h,Nat.zero_le]

variable {p : ℕ → Bool} {lo hi m k : ℕ}

/-- Extend a left cut across a true midpoint. -/
theorem Cut.left_step (h : Cut p lo m k) (hr : Rising p lo hi)
    (hm : m < hi) (hp : p m = true) : Cut p lo hi k := by
  refine ⟨h.left,h.right.trans hm.le,?_⟩
  intro i hl hu
  rcases lt_or_ge i m with hi' | hi'
  · exact h.spec i hl hi'
  · exact iff_of_true (hr m i (h.left.trans h.right) hi' hu hp) (h.right.trans hi')

/-- Extend a right cut across a false midpoint. -/
theorem Cut.right_step (h : Cut p (m+1) hi k) (hr : Rising p lo hi)
    (hm : lo ≤ m) (hp : ¬ p m = true) : Cut p lo hi k := by
  have ht := h.left
  have hu := h.right
  refine ⟨by omega,hu,?_⟩
  intro i hl hi'
  rcases lt_or_ge i (m+1) with he | he
  · exact iff_of_false (fun hh => hp (hr i m hl (by omega) (by omega) hh)) (by omega)
  · exact h.spec i he hi'

/-- Correctness for every interval of cardinality strictly below 2^d,
including the empty interval and both constant predicates. -/
theorem seek_correct (d : ℕ) (hl : lo ≤ hi) (hb : hi-lo < 2^d)
    (hr : Rising p lo hi) : Cut p lo hi (seek p d lo hi).1 := by
  induction d generalizing lo hi with
  | zero =>
    rw [pow_zero] at hb
    exact ⟨le_rfl,hl,fun i h₁ h₂ => by omega⟩
  | succ d ih =>
    rw [seek]
    by_cases he : lo < hi
    · simp only [ite_eq_left he]
      rw [pow_succ] at hb
      split
      · next hp =>
        exact (ih (by omega) (by omega)
          (fun i j h₁ h₂ h₃ => hr i j h₁ h₂ (by omega))).left_step hr (by omega) hp
      · next hp =>
        exact (ih (by omega) (by omega)
          (fun i j h₁ h₂ h₃ => hr i j (by omega) h₂ h₃)).right_step hr (by omega) hp
    · rw [ite_eq_right he]
      exact ⟨le_rfl,hl,fun i h₁ h₂ => by omega⟩

/-- The binary logarithm of the length plus one suffices for all subintervals. -/
def fuel (lo hi : ℕ) : ℕ := Nat.clog 2 (hi-lo+1)

/-- The exact depth bound on the unsplit interval. -/
theorem fuel_bound (lo hi : ℕ) : hi-lo < 2^fuel lo hi :=
  Nat.le_pow_clog (by decide : 1 < 2) (hi-lo+1)

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
