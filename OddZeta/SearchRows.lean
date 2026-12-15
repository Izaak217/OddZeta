module

import Batteries.Tactic.Lint
public import OddZeta.SearchSlope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRows · v0.3.1

A concrete two-row inverse. Every positivity, monotonicity and summability hypothesis is discharged for the original rational kernel.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel PowerSeries

/-- Tail mass with zero-based start j, corresponding to u = j+1. -/
noncomputable def massSum (n j : ℕ) : ℝ :=
  4 * (-1:ℝ)^n * (zetaReal 3 - R 0 (j+1) n)

/-- Tail of mass times slope, with the same indexing convention. -/
noncomputable def slopeSum (n j : ℕ) : ℝ :=
  12 * (-1:ℝ)^n * (zetaReal 4 - R 1 (j+1) n)

/-- The actual mass and slope realize the two positive moment tails. -/
noncomputable def tails : RowInverse.Tails where
  w n i := (weight n (i+1):ℝ)
  g n i := (slope n (i+1):ℝ)
  A := massSum
  C := slopeSum
  pos n i := by exact_mod_cast weight_pos n (Nat.succ_pos i)
  mass i := by
    intro n k h
    exact Rat.cast_lt.mpr (weight_order (Nat.succ_pos i) h)
  rise i := by
    intro n k h
    exact Rat.cast_lt.mpr (slope_rise (Nat.succ_pos i) h)
  fall n := by
    intro i j h
    exact Rat.cast_lt.mpr (slope_fall n h)
  sumA n j := by
    have he := normalized_sum 0 n j
    rw [show (scale 0:ℝ) = 4 by norm_num [scale]] at he
    exact he
  sumC n j := by
    have he := normalized_sum 1 n j
    rw [show (scale 1:ℝ) = 12 by norm_num [scale]] at he
    refine he.congr_fun (fun i => ?_)
    rw [weight, centered_one n (Nat.succ_pos i)]
    split
    · push_cast
      ring
    · rfl

/-- The mass is positive at every start. -/
theorem massSum_pos (n j : ℕ) : 0 < massSum n j := by
  have h : 0 < ∑' i : ℕ, if j ≤ i then tails.w n i else 0 := by
    refine (tails.sumA n j).summable.tsum_pos ?_ j ?_
    · intro i
      split
      · exact (tails.pos n i).le
      · exact le_rfl
    · rw [ite_eq_left le_rfl]
      exact tails.pos n j
  rw [(tails.sumA n j).tsum_eq] at h
  exact h

/-- Equal third-order rows force the same parity without requiring an
exact comparison of a rational input with the zeta value. -/
theorem row_parity {n k j t : ℕ} (ha : R 0 (j+1) n = R 0 (t+1) k) :
    (-1:ℝ)^n = (-1:ℝ)^k := by
  have h₁ := massSum_pos n j
  have h₂ := massSum_pos k t
  rw [massSum, ha] at h₁
  rw [massSum] at h₂
  rcases neg_one_pow_eq_or ℝ n with hn | hn <;>
    rcases neg_one_pow_eq_or ℝ k with hk | hk <;>
    rw [hn] at h₁ <;> rw [hk] at h₂ <;> rw [hn, hk] <;> linarith

/-- The third and fourth rational rows uniquely determine both indices,
including the parity and the starting point. -/
theorem rows_injective {n k N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ha : R 0 N n = R 0 M k) (hc : R 1 N n = R 1 M k) :
    n = k ∧ N = M := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hs := row_parity ha
  have he : (n,j) = (k,t) := by
    apply tails.injective
    change (massSum n j, slopeSum n j) = (massSum k t, slopeSum k t)
    rw [massSum, massSum, slopeSum, slopeSum, hs, ha, hc]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨rfl,rfl⟩

/-- Monotonicity in the order at a fixed abscissa. -/
theorem order_strict (j : ℕ) : StrictAnti (fun n => massSum n j) := tails.order j

/-- Monotonicity in the abscissa at a fixed order. -/
theorem start_strict (n : ℕ) : StrictAnti (massSum n) := tails.start n

/-- Signed difference test at the two adjacent starts of a bracket. -/
theorem sign_test {n k j t : ℕ} (ha : massSum n (j + 1) ≤ massSum k t)
    (hb : massSum k t ≤ massSum n j) :
    let d := slopeSum k t - slopeSum n j - (slope n (j+1):ℝ) * (massSum k t - massSum n j)
    (n < k → 0 < d) ∧ (k < n → d < 0) ∧ (k = n → d = 0) :=
  tails.decision ha hb

end OddZeta.Search

#lint+ docBlameThm
