module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodPath

import Mathlib.Tactic.Ring

/-! # Highest homogeneous part of a relation on the special linear group · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period

open Elliptic Polynomial Finset

variable {K : Type} [Field K]

/-- The degree-n part of a linear dependence among the matrix entries.
The summation bounds are tied to n, so there are no zero padding columns. -/
def level (c : ℕ → ℕ → ℕ → K) (n : ℕ) (M : Mat K) : K :=
  ∑ b ∈ range (n+1), ∑ j ∈ range (n+1), c n b j * harmonic n b j M

/-- Pulling the relation back along a scalar. -/
theorem level_scale (c : ℕ → ℕ → ℕ → K) (n : ℕ) (t : K) (M : Mat K) :
    level c n (t • M) = t^n * level c n M := by
  unfold level
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [harmonic_scale (Nat.lt_succ_iff.mp (mem_range.mp hj)), mul_left_comm]

/-- Simultaneous regularity on the ambient matrix space. -/
theorem level_regular {I : Type} (c : ℕ → ℕ → ℕ → K) (n : ℕ) (i : I) :
    Regular (fun A : I → Mat K => level c n (A i)) := by
  unfold level
  refine Regular.sum _ _ fun b _ => Regular.sum _ _ fun j _ => ?_
  exact (Regular.const _).mul (component_regular i _ _ _)

/-- On the cone of matrices of rank one only the highest nonzero level
is needed. This proof uses the polynomial identity on a punctured arc. -/
theorem highest_level [Infinite K] (c : ℕ → ℕ → ℕ → K) (N : ℕ)
    (dep : ∀ M : Mat K, det M = 1 → (∑ n ∈ range (N+1), level c n M) = 0)
    (u v : K) : level c N (arc u v 0) = 0 := by
  choose P hP using fun n => arc_regular (level_regular c n ()) u v
  let f := ∑ n ∈ range (N+1), X^(N-n) * P n
  have h : ∀ t : K, t ≠ 0 → f.eval t = 0 := by
    intro t ht
    calc
      _ = t^N * (∑ n ∈ range (N+1), level c n (t⁻¹ • arc u v t)) := by
        unfold f
        rw [eval_finsetSum, mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hle : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
        rw [eval_mul, eval_pow, eval_X, hP, level_scale, ← mul_assoc, inv_pow,
          ← pow_sub₀ _ ht hle]
      _ = 0 := by rw [dep _ (arc_unit u v ht), mul_zero]
  have h0 := fill_origin f h
  unfold f at h0
  rw [eval_finsetSum, sum_eq_single N] at h0
  · simpa [hP] using h0
  · intro n hn hne
    have hlt : n < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hn)) hne
    simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']
  · simp

end OddZeta.V3.Period

#lint+ docBlameThm
