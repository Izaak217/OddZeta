module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.Ring

/-! # Exact brackets on arbitrarily tall ladders · v3.0.0

Coordinates above the height are padded with zeros. A bracket of length r
has only the (0,r) entry on every ladder. This includes all the high columns
of an older ladder on which the order-r coefficient vanishes.
-/

@[expose] public section

namespace OddZeta.V3.Ladder

variable {K : Type} [Field K]

/-- Endomorphisms of padded columns. -/
abbrev Op (K : Type) [Field K] := Module.End K (ℕ → K)

/-- A homogeneous first-step operator. -/
def step (n : ℕ) (a b : K) : Op K where
  toFun v i := if i < n then (if i = 0 then a else b) * v (i+1) else 0
  map_add' v w := by ext i; by_cases h : i < n <;> simp [h, mul_add]
  map_smul' c v := by ext i; by_cases h : i < n <;> simp [h, mul_left_comm]

/-- A homogeneous single entry in the top row. -/
def point (n r : ℕ) (z : K) : Op K where
  toFun v i := if i = 0 ∧ r ≤ n then z * v r else 0
  map_add' v w := by ext i; by_cases h : i = 0 ∧ r ≤ n <;> simp [h, mul_add]
  map_smul' c v := by ext i; by_cases h : i = 0 ∧ r ≤ n <;> simp [h, mul_left_comm]

/-- Lie commutator in the endomorphism algebra. -/
def comm (X Y : Op K) : Op K := X * Y - Y * X

/-- The first two letters give the alternating determinant. -/
theorem comm_step (n : ℕ) (a b c d : K) :
    comm (step n a b) (step n c d) = point n 2 (a*d-c*b) := by
  ext v i
  cases i with
  | zero =>
    by_cases h : 2 ≤ n
    · have h₀ : 0 < n := by omega
      have h₁ : 1 < n := by omega
      simp [comm, step, point, h, h₀, h₁]
      ring
    · have h₁ : ¬ 1 < n := by omega
      simp [comm, step, point, h, h₁]
  | succ i =>
    by_cases hj : i + 1 < n
    · by_cases hl : i + 1 + 1 < n
      · simp [comm, step, point, hj, hl]
        ring
      · simp [comm, step, point, hj, hl]
    · simp [comm, step, point, hj]

/-- Each further bracket contributes only the positive step. -/
theorem comm_point (n r : ℕ) (hr : 0 < r) (z a b : K) :
    comm (point n r z) (step n a b) = point n (r+1) (z*b) := by
  ext v i
  cases i with
  | zero =>
    by_cases h : r < n
    · have he : r + 1 ≤ n := h
      simp [comm, step, point, he, h.le, h, hr.ne', mul_assoc]
    · have he : ¬ r + 1 ≤ n := h
      simp [comm, step, point, he, h]
  | succ i => simp [comm, step, point]

/-- The iterated bracket, with the last test at the head of the list. -/
def word (n : ℕ) (a b c d : K) : List (K × K) → Op K
  | [] => comm (step n a b) (step n c d)
  | w :: l => comm (word n a b c d l) (step n w.1 w.2)

/-- All entries of the operator, including those beyond the tested order. -/
theorem word_eq (n : ℕ) (a b c d : K) (l : List (K × K)) :
    word n a b c d l = point n (l.length+2) ((a*d-c*b)*(l.map Prod.snd).prod) := by
  induction l with
  | nil => simp [word, comm_step]
  | cons w l h =>
    rw [word, h, comm_point _ _ (by omega), List.map_cons, List.prod_cons, List.length_cons]
    congr 1
    ring

/-- Vanishing kills the whole operator on every older ladder. -/
theorem word_zero (a b c d : K) (l : List (K × K))
    (h : (a*d-c*b)*(l.map Prod.snd).prod = 0) (n : ℕ) :
    word n a b c d l = 0 := by
  rw [word_eq, h]
  ext v i
  simp [point]

/-- A bracket acts trivially below its degree. -/
theorem short (n : ℕ) (a b c d : K) (l : List (K × K)) (h : n < l.length+2) :
    word n a b c d l = 0 := by
  rw [word_eq]
  ext v i
  simp [point, h.not_ge]

/-- Its exponential has no terms beyond the linear one. -/
theorem square_zero (n r : ℕ) (z : K) (hr : 0 < r) :
    point n r z * point n r z = 0 := by
  ext v i
  simp [point, hr.ne']

end OddZeta.V3.Ladder

#lint+ docBlameThm
