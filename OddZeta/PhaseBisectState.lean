module

import Batteries.Tactic.Lint
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectState · v0.3.1

Executable consecutive convergents and their exact error invariant.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Two consecutive convergents, current first, and their nonnegative absolute errors. -/
structure State where
  /-- Current numerator. -/
  a : ℤ
  /-- Current denominator. -/
  q : ℕ
  /-- Preceding numerator. -/
  b : ℤ
  /-- Preceding denominator. -/
  p : ℕ
  /-- Current absolute residual. -/
  r : ℚ
  /-- Preceding absolute residual. -/
  s : ℚ

/-- Consecutive residuals have opposite signs, and the two columns have unit area. -/
structure Good (x : ℚ) (w : State) : Prop where
  /-- Current denominator is positive. -/
  pos : 0 < w.q
  /-- Denominators grow weakly. -/
  grows : w.p ≤ w.q
  /-- The new residual is nonnegative. -/
  nonneg : 0 ≤ w.r
  /-- The earlier residual is at least as large. -/
  order : w.r ≤ w.s
  /-- Exact determinant identity in absolute coordinates. -/
  area : (w.q:ℚ)*w.s + w.p*w.r = 1
  /-- Both rational residual identities with a common orientation. -/
  sign : ∃ σ : ℚ, |σ| = 1 ∧ w.q*x-w.a = σ*w.r ∧ w.p*x-w.b = -σ*w.s

/-- Seed the Euclidean algorithm at the integral part, also for negative slopes. -/
def start (x : ℚ) : State := ⟨⌊x⌋,1,1,0,x-⌊x⌋,1⟩

/-- The two initial columns obey the invariant. -/
theorem start_good (x : ℚ) : Good x (start x) := by
  refine ⟨by simp [start],by simp [start],sub_nonneg.mpr (Int.floor_le x),?_,?_,1,abs_one,?_,?_⟩
  · change x-⌊x⌋ ≤ 1
    linarith [Int.lt_floor_add_one x]
  all_goals simp [start]

/-- The next continued-fraction quotient is always computed with exact rationals. -/
def quotient (w : State) : ℕ := ⌊w.s/w.r⌋₊

/-- One continued fraction update. It is invoked only at a nonzero residual. -/
def advance (w : State) : State :=
  let k := quotient w
  ⟨w.b + k*w.a,w.p+k*w.q,w.a,w.q,w.s-k*w.r,w.r⟩

variable {x : ℚ} {w : State}

/-- Positivity and the two Euclidean remainder inequalities. -/
theorem quotient_spec (h : Good x w) (hr : 0 < w.r) :
    1 ≤ quotient w ∧ 0 ≤ w.s - quotient w*w.r ∧ w.s - quotient w*w.r ≤ w.r := by
  have h₁ : 1 ≤ w.s/w.r := (one_le_div hr).mpr h.order
  have h₂ := (le_div_iff₀ hr).mp (Nat.floor_le (zero_le_one.trans h₁))
  have h₃ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (w.s/w.r))
  unfold quotient
  exact ⟨Nat.le_floor (by simpa using h₁),sub_nonneg.mpr h₂,by linarith⟩

/-- One step gains at least the sum of the two previous denominators. -/
theorem next_growth (h : Good x w) (hr : 0 < w.r) : w.p+w.q ≤ (advance w).q :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (quotient_spec h hr).1) _

/-- The exact orientation changes sign while the determinant is preserved. -/
theorem next_good (h : Good x w) (hr : 0 < w.r) : Good x (advance w) := by
  obtain ⟨_,hl,hu⟩ := quotient_spec h hr
  have hg : w.q ≤ (advance w).q := (Nat.le_add_left _ _).trans (next_growth h hr)
  obtain ⟨σ,hσ,h₁,h₂⟩ := h.sign
  refine ⟨h.pos.trans_le hg,hg,hl,hu,?_, -σ,by rw [abs_neg,hσ],?_,?_⟩
  · simp only [advance,Nat.cast_add,Nat.cast_mul]
    linarith only [h.area]
  · simp only [advance,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linarith only [h₂,congrArg (fun t => (quotient w:ℚ)*t) h₁]
  · simpa only [advance,neg_neg] using h₁

/-- The residual times the current denominator is at most one. -/
theorem residual_le (h : Good x w) : (w.q:ℚ)*w.r ≤ 1 :=
  (mul_le_mul_of_nonneg_left h.order (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.nonneg)).trans_eq h.area)

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
