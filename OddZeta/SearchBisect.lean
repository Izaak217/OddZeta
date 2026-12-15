module

import Batteries.Tactic.Lint
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchBisect · v0.3.1

Two finite bisections with a proved ceiling-logarithmic budget.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- At most d comparisons on a closed interval, stopping as soon as the
trial index is the target or the interval becomes a singleton. -/
def seek (test : ℕ → Ordering) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | d+1, l, r =>
    if l < r then
      let m := (l+r)/2
      match test m with
      | .lt => seek test d l (m-1)
      | .gt => seek test d (m+1) r
      | .eq => m
    else l

/-- Exact recovery within the specified comparison budget. -/
theorem seek_spec {test : ℕ → Ordering} {x : ℕ} (ht : ∀ i, test i = compare x i)
    {d l r : ℕ} (hl : l ≤ x) (hr : x ≤ r) (hd : r-l+1 ≤ 2^d) : seek test d l r = x := by
  induction d generalizing l r with
  | zero =>
    rw [pow_zero] at hd
    rw [seek]
    omega
  | succ d ih =>
    rw [pow_succ] at hd
    rw [seek]
    split
    · dsimp only
      rw [ht]
      cases he : compare x ((l+r)/2) with
      | lt =>
        have := Nat.compare_eq_lt.mp he
        exact ih hl (by omega) (by omega)
      | gt =>
        have := Nat.compare_eq_gt.mp he
        exact ih (by omega) hr (by omega)
      | eq => exact (Nat.compare_eq_eq.mp he).symm
    · omega

/-- Search using the exact ceiling of the binary logarithm of the cardinality. -/
def bisect (test : ℕ → Ordering) (l r : ℕ) : ℕ :=
  seek test (Nat.clog 2 (r-l+1)) l r

/-- A uniquely signed target is found by the finite search. -/
theorem bisect_spec {test : ℕ → Ordering} {x l r : ℕ} (hl : l ≤ x) (hr : x ≤ r)
    (ht : ∀ i, test i = compare x i) : bisect test l r = x :=
  seek_spec ht hl hr (Nat.le_pow_clog (by decide) _)

/-- Halve a sign bracket until it consists of two consecutive indices. -/
def bracket (f : ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | d+1, l, r =>
    if l+1 < r then
      let m := (l+r)/2
      if f m ≤ 0 then bracket f d m r else bracket f d l m
    else l

/-- The bracketing rule needs only signs at the two endpoints. -/
theorem bracket_spec {f : ℕ → ℚ} {d l r : ℕ} (h : l < r)
    (hl : f l ≤ 0) (hr : 0 ≤ f r) (hd : r-l ≤ 2^d) :
    let j := bracket f d l r
    l ≤ j ∧ j < r ∧ f j ≤ 0 ∧ 0 ≤ f (j+1) := by
  induction d generalizing l r with
  | zero =>
    rw [pow_zero] at hd
    have he : l+1 = r := by omega
    exact ⟨le_rfl,h,hl,he.symm ▸ hr⟩
  | succ d ih =>
    rw [pow_succ] at hd
    rw [bracket]
    split
    · dsimp only
      split
      next hm =>
        have he := ih (by omega : (l+r)/2 < r) hm hr (by omega)
        exact ⟨(by omega : l ≤ (l+r)/2).trans he.1, he.2⟩
      next hm =>
        have he := ih (by omega : l < (l+r)/2) hl (le_of_not_ge hm) (by omega)
        exact ⟨he.1,he.2.1.trans (by omega),he.2.2⟩
    · have he : l+1 = r := by omega
      exact ⟨le_rfl,h,hl,he.symm ▸ hr⟩

/-- Bracket using the exact logarithmic budget for this width. -/
def adjacent (f : ℕ → ℚ) (l r : ℕ) : ℕ :=
  bracket f (Nat.clog 2 (r-l)) l r

/-- Even at endpoint equalities the final adjacent pair has the right signs. -/
theorem adjacent_spec {f : ℕ → ℚ} {l r : ℕ} (h : l < r)
    (hl : f l ≤ 0) (hr : 0 ≤ f r) :
    let j := adjacent f l r
    l ≤ j ∧ j < r ∧ f j ≤ 0 ∧ 0 ≤ f (j+1) :=
  bracket_spec h hl hr (Nat.le_pow_clog (by decide) _)

end OddZeta.Search

#lint+ docBlameThm
