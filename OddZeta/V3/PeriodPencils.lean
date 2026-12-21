module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodSpan

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-! # Multiplication by the four marked entries · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset Polynomial
variable {F K T : Type} [Field F] [Field K] [Algebra F K]
    {W : Submodule F (T → K)} {M : T → Mat K} {u : T → K}

/-- Recovering the other entry of the first column at coefficient zero. -/
theorem left_zero (A : Mat K) (r s : ℕ) :
    component (r+1) s 0 A = A.1.1 * component r s 0 A := by
  rw [component, pow_succ', mul_assoc, pencil_zero, component]

/-- The adjacent coefficient of a longer first power. -/
theorem left_positive (A : Mat K) (r s k : ℕ) :
    component (r+1) s (k+1) A =
      A.1.1 * component r s (k+1) A + A.1.2 * component r s k A := by
  rw [component, pow_succ', mul_assoc, pencil_succ, component, component]

/-- The constant coefficient when one more copy of the second column is used. -/
theorem right_zero (A : Mat K) (r s : ℕ) :
    component r (s+1) 0 A = A.2.1 * component r s 0 A := by
  rw [component, pow_succ', mul_left_comm, pencil_zero, component]

/-- The analogous step with one more second column. -/
theorem right_positive (A : Mat K) (r s k : ℕ) :
    component r (s+1) (k+1) A =
      A.2.1 * component r s (k+1) A + A.2.2 * component r s k A := by
  rw [component, pow_succ', mul_left_comm, pencil_succ, component, component]

/-- Multiplication by the top entry of the first column. -/
theorem Complete.upper_left [CharZero F] (h : Complete W M u)
    (δ : F) (hd : ∀ t, det (M t) = algebraMap F K δ) :
    Complete W M (fun t => (M t).1.1 * u t) := by
  intro r s k
  cases k with
  | zero =>
    convert h (r+1) s 0 using 1
    funext t
    rw [left_zero]
    ring
  | succ k =>
    convert W.sub_mem (h (r+1) s (k+1)) (h.lower_left δ hd r s k) using 1
    funext t
    simp only [Pi.sub_apply, left_positive]
    ring

/-- Multiplication by the top entry of the second column. -/
theorem Complete.upper_right [CharZero F] (h : Complete W M u)
    (δ : F) (hd : ∀ t, det (M t) = algebraMap F K δ) :
    Complete W M (fun t => (M t).2.1 * u t) := by
  intro r s k
  cases k with
  | zero =>
    convert h r (s+1) 0 using 1
    funext t
    rw [right_zero]
    ring
  | succ k =>
    convert W.sub_mem (h r (s+1) (k+1)) (h.lower_right δ hd r s k) using 1
    funext t
    simp only [Pi.sub_apply, right_positive]
    ring

/-- Degree zero in a complete family recovers the other factors. -/
theorem Complete.base (h : Complete W M u) : u ∈ W := by
  simpa [component] using h 0 0 0

end OddZeta.V3.Period

#lint+ docBlameThm
