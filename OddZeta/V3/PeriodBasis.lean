module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodArc

import Mathlib.Tactic.Ring

/-! # Separation of all matrix coefficients with a common determinant · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period

open Elliptic Polynomial Finset

variable {K : Type} [Field K]

/-- A polynomial vanishing at every point has zero coefficient vector. -/
theorem coeff_vanish [Infinite K] (c : ℕ → K) (N : ℕ)
    (h : ∀ x : K, (∑ i ∈ range (N+1), c i * x^i) = 0)
    (i : ℕ) (hi : i ≤ N) : c i = 0 := by
  have p0 : (∑ j ∈ range (N+1), C (c j) * X^j : K[X]) = 0 := by
    refine Polynomial.funext fun r => ?_
    simpa [eval_finsetSum] using h r
  have hi' : i ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_iff.mpr hi)
  have e := congrArg (fun p : K[X] => p.coeff i) p0
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, hi'] using e

/-- Separation at the highest degree by independent powers of the arc parameters. -/
theorem highest_coeff [CharZero K] [Infinite K] (c : ℕ → ℕ → ℕ → K) (N : ℕ)
    (dep : ∀ M : Mat K, det M = 1 → (∑ n ∈ range (N+1), level c n M) = 0)
    (b j : ℕ) (hb : b ≤ N) (hj : j ≤ N) : c N b j = 0 := by
  have e (u v : K) : (∑ i ∈ range (N+1),
      ((∑ k ∈ range (N+1), c N i k * v^k) * (N.choose (N-i) : K)) * u^i) = 0 := by
    rw [← highest_level c N dep u v]
    unfold level
    refine sum_congr rfl fun i hi => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [harmonic_limit (Nat.lt_succ_iff.mp (mem_range.mp hi)) (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    ring
  have hpos : (N.choose (N-b) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le N b)).ne'
  apply coeff_vanish (c N b) N _ j hj
  intro v
  exact (mul_eq_zero.mp (coeff_vanish (fun i =>
    (∑ k ∈ range (N+1), c N i k * v^k) * (N.choose (N-i) : K)) N
    (fun u => e u v) b hb)).resolve_right hpos

/-- One determinant-one variable separates every degree and matrix entry
of every symmetric power, including degree zero. -/
theorem all_coeff [CharZero K] [Infinite K] (c : ℕ → ℕ → ℕ → K) (N : ℕ)
    (dep : ∀ M : Mat K, det M = 1 → (∑ n ∈ range (N+1), level c n M) = 0)
    (n b j : ℕ) (hn : n ≤ N) (hb : b ≤ n) (hj : j ≤ n) : c n b j = 0 := by
  induction N with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact highest_coeff c 0 dep b j hb hj
  | succ N ih =>
    rcases hn.eq_or_lt with h | h
    · subst n
      exact highest_coeff c (N+1) dep b j hb hj
    · apply ih _ (Nat.lt_succ_iff.mp h)
      intro M hd
      have hh := dep M hd
      have hz : level c (N+1) M = 0 := by
        refine sum_eq_zero fun i hi => sum_eq_zero fun k hk => ?_
        rw [highest_coeff c (N+1) dep i k (Nat.lt_succ_iff.mp (mem_range.mp hi))
          (Nat.lt_succ_iff.mp (mem_range.mp hk)), zero_mul]
      rwa [sum_range_succ, hz, add_zero] at hh

end OddZeta.V3.Period

#lint+ docBlameThm
