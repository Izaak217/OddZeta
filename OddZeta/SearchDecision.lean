module

import Batteries.Tactic.Lint
public import OddZeta.SearchRows
public import OddZeta.SearchEval
public import OddZeta.SearchBisect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchDecision · v0.3.1

Rational order and start decisions for the concrete inverse, including endpoint cases.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel

/-- A signed rational comparison. -/
def sign (v : ℚ) : Ordering :=
  if v < 0 then .lt else if 0 < v then .gt else .eq

/-- Difference of the target mass from the mass at a trial point. -/
def diffA (x : ℚ) (n j : ℕ) : ℚ :=
  4 * (-1:ℚ)^n * (row 0 n (j+1) - x)

/-- Difference of the target first moment from the trial first moment. -/
def diffC (y : ℚ) (n j : ℕ) : ℚ :=
  12 * (-1:ℚ)^n * (row 1 n (j+1) - y)

/-- Test at a sign bracket in the start coordinate. -/
def chord (x y : ℚ) (n j : ℕ) : ℚ := diffC y n j - slope n (j+1) * diffA x n j

/-- Test for the order bisection, using only rational calculations. -/
def orderChoice (x y : ℚ) (l r n : ℕ) : Ordering :=
  if 0 < diffA x n l then .lt
  else if diffA x n r < 0 then .gt
  else if l = r then .eq
  else sign (chord x y n (adjacent (diffA x n) l r))

/-- A fixed parity cancels the zeta value from the mass difference. -/
theorem diffA_eq {n k : ℕ} (hs : (-1:ℝ)^n = (-1:ℝ)^k) (t j : ℕ) :
    (diffA (R 0 (t+1) k) n j:ℝ) = massSum k t - massSum n j := by
  rw [diffA, row_eq, massSum, massSum]
  push_cast
  rw [hs]
  ring

/-- The same fixed parity cancels the other zeta value. -/
theorem diffC_eq {n k : ℕ} (hs : (-1:ℝ)^n = (-1:ℝ)^k) (t j : ℕ) :
    (diffC (R 1 (t+1) k) n j:ℝ) = slopeSum k t - slopeSum n j := by
  rw [diffC, row_eq, slopeSum, slopeSum]
  push_cast
  rw [hs]
  ring

/-- The rational signed test decides whether the target order is below,
above or equal to the trial order when a valid bracket has been found. -/
theorem chord_spec {n k t j : ℕ} (hs : (-1:ℝ)^n = (-1:ℝ)^k)
    (ha : diffA (R 0 (t+1) k) n j ≤ 0) (hb : 0 ≤ diffA (R 0 (t+1) k) n (j+1)) :
    sign (chord (R 0 (t+1) k) (R 1 (t+1) k) n j) = compare k n := by
  have ha' : massSum k t ≤ massSum n j := by
    rw [← sub_nonpos, ← diffA_eq hs]
    exact_mod_cast ha
  have hb' : massSum n (j+1) ≤ massSum k t := by
    rw [← sub_nonneg, ← diffA_eq hs]
    exact_mod_cast hb
  have ht := sign_test hb' ha'
  let v := chord (R 0 (t+1) k) (R 1 (t+1) k) n j
  have he : (v:ℝ) = slopeSum k t - slopeSum n j -
      (slope n (j+1):ℝ) * (massSum k t - massSum n j) := by
    unfold v chord
    rw [Rat.cast_sub, Rat.cast_mul, diffC_eq hs, diffA_eq hs]
  change sign v = compare k n
  rcases lt_trichotomy k n with h | h | h
  · have hh : v < 0 := by
      rw [← Rat.cast_lt (K := ℝ), he, Rat.cast_zero]
      exact ht.2.1 h
    rw [sign, ite_eq_left hh, Nat.compare_eq_lt.mpr h]
  · have hh : v = 0 := by
      have hz : (v:ℝ) = 0 := he.trans (ht.2.2 h)
      exact_mod_cast hz
    simp [hh, sign, Nat.compare_eq_eq.mpr h]
  · have hh : 0 < v := by
      rw [← Rat.cast_lt (K := ℝ), he, Rat.cast_zero]
      exact ht.1 h
    rw [sign, ite_eq_right (not_lt.mpr hh.le), ite_eq_left hh, Nat.compare_eq_gt.mpr h]

/-- The order test is exact even when the target is not bracketed at the
trial order or the start interval has only one member. -/
theorem orderChoice_spec {n k l r t : ℕ} (hs : (-1:ℝ)^n = (-1:ℝ)^k)
    (hl : l ≤ t) (hr : t ≤ r) :
    orderChoice (R 0 (t+1) k) (R 1 (t+1) k) l r n = compare k n := by
  rw [orderChoice]
  split
  next h =>
    have ht : massSum n l < massSum k t := by
      rw [← sub_pos, ← diffA_eq hs]
      exact_mod_cast h
    symm
    apply Nat.compare_eq_lt.mpr
    by_contra! h'
    exact ht.not_ge (((start_strict k).antitone hl).trans ((order_strict l).antitone h'))
  next h =>
    split
    next h' =>
      have ht : massSum k t < massSum n r := by
        rw [← sub_neg, ← diffA_eq hs]
        exact_mod_cast h'
      symm
      apply Nat.compare_eq_gt.mpr
      by_contra! h''
      exact ht.not_ge (((start_strict n).antitone hr).trans ((order_strict t).antitone h''))
    next h' =>
      split
      next he =>
        have he' : t = l := by omega
        subst t
        subst r
        have hd := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
        have hh : massSum k l = massSum n l := by
          rw [← sub_eq_zero, ← diffA_eq hs, hd, Rat.cast_zero]
        exact (Nat.compare_eq_eq.mpr ((order_strict l).injective hh)).symm
      next he =>
        have hb := adjacent_spec (by omega : l < r) (le_of_not_gt h) (le_of_not_gt h')
        exact chord_spec hs hb.2.2.1 hb.2.2.2

/-- Start comparison after the correct order has been found. -/
theorem startChoice_spec (n t j : ℕ) :
    sign (-diffA (R 0 (t+1) n) n j) = compare t j := by
  have he : (diffA (R 0 (t+1) n) n j:ℝ) = massSum n t - massSum n j :=
    diffA_eq rfl t j
  rcases lt_trichotomy t j with h | rfl | h
  · have hh : 0 < diffA (R 0 (t+1) n) n j := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, he]
      exact sub_pos.mpr (start_strict n h)
    rw [sign, ite_eq_left (neg_neg_of_pos hh), Nat.compare_eq_lt.mpr h]
  · simp [diffA, row_eq, sign]
  · have hh : diffA (R 0 (t+1) n) n j < 0 := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, he]
      exact sub_neg.mpr (start_strict n h)
    rw [sign, ite_eq_right (not_lt.mpr (neg_pos.mpr hh).le), ite_eq_left (neg_pos.mpr hh),
      Nat.compare_eq_gt.mpr h]

end OddZeta.Search

#lint+ docBlameThm
