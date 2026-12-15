module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMonotone

/-! # OddZeta.SingleRowSign · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- A complete order increment is positive. -/
theorem column_pos {A n j : ℕ} (hA : 0 < A) (hn : 0 < n) (hj : 0 < j) (e : ℕ) :
    0 < column A n e j :=
  sum_pos (fun t _ => piece_pos hA hn hj e t) (nonempty_range_iff.mpr (by omega))

/-- Adjacent column comparison, including the order step. -/
theorem column_lt {A n j : ℕ} (hA : 0 < A) (hn : 0 < n) (hj : 2 ≤ j) (e : ℕ) :
    column A n e (j+1) < column A n e j :=
  sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    (fun t _ => piece_lt hA hn hj e t)

/-- Every nonempty finite alternating sum of a strictly decreasing positive
sequence is positive, and is bounded above by its first term. -/
theorem alternating (f : ℕ → ℚ) (hf : ∀ j, 2 ≤ j → 0 < f j)
    (hlt : ∀ j, 2 ≤ j → f (j+1) < f j) (h n : ℕ) (hn : 2 ≤ n) :
    let S := ∑ i ∈ range h, (-1 : ℚ)^i * f (n+i)
    0 ≤ S ∧ S ≤ f n ∧ (0 < h → 0 < S) := by
  induction h generalizing n with
  | zero => simpa using (hf n hn).le
  | succ h ih =>
    obtain ⟨hlo,hhi,_⟩ := ih (n+1) (by omega)
    dsimp only
    rw [sum_range_succ']
    have he : (∑ i ∈ range h, (-1:ℚ)^(i+1) * f (n+(i+1))) =
        -(∑ i ∈ range h, (-1:ℚ)^i * f (n+1+i)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [show n+(i+1) = n+1+i by omega, pow_succ]; ring
    simp only [he, pow_zero, one_mul, Nat.add_zero]
    exact ⟨by linarith [hlt n hn], by linarith, fun _ => by linarith [hlt n hn]⟩

/-- The signed numerator cannot vanish, uniformly at all delays. -/
theorem short_bounds {A n h : ℕ} (hA : 0 < A) (hn : 2 ≤ n) (hh : 0 < h) (e : ℕ) :
    0 < short A n h e ∧ short A n h e ≤ column A n e n := by
  have hn' : 0 < n := by omega
  obtain ⟨_,hu,hl⟩ := alternating (column A n e)
    (fun j hj => column_pos hA hn' (by omega) e)
    (fun _ hj => column_lt hA hn' hj e) h n hn
  exact ⟨hl hh,hu⟩

/-- A direct polynomial upper bound for either type of numerator. -/
theorem coefficient_bound {j y N : ℕ} (hj : j+1 ≤ N) (hy : y ≤ N) (A t : ℕ) :
    coefficient A t j y ≤ 13 * N^2 := by
  rw [coefficient]
  split
  · have hx : y-1 ≤ N := by omega
    nlinarith only [Nat.pow_le_pow_left hx 2, Nat.pow_le_pow_left hj 2, Nat.mul_le_mul hj hx]
  · have h := Nat.mul_le_mul (by omega : 4*j+2 ≤ 4*N) (by omega : j+2*y ≤ 3*N)
    nlinarith only [h,sq_nonneg N]

/-- An upper bound for the entire signed sum; polynomial growth suffices
because only its logarithm enters the overlap estimate. -/
theorem short_upper {A n h : ℕ} (hA : 0 < A) (hn : 2 ≤ n) (hh : 0 < h) (e : ℕ) :
    short A n h e ≤ ((13 * (A+1) * (n + A*n + e + A+1)^2 : ℕ) : ℚ) := by
  let N := n + A*n + e + A+1
  refine (short_bounds hA hn hh e).2.trans ?_
  calc
    _ ≤ ∑ _t ∈ range (A+1), ((13 * N^2 : ℕ) : ℚ) := by
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.mp ht
      let y := A*n+e+t
      have hy : A*n ≤ y := by unfold y; omega
      have hy' : 0 < y := by unfold y; positivity
      have hd : base n (A*n) ≤ base n y * (4*n+2) := by
        refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul hy (choose_pair_mono le_rfl hy)) _)
      have hc := coefficient_bound (show n+1 ≤ N by unfold N; omega)
        (show y ≤ N by unfold y N; omega) A t
      have hb := base_pos n hy'
      have hd' : (0:ℚ) < ((base n y * (4*n+2) : ℕ) : ℚ) := by positivity
      rw [piece]
      apply (div_le_iff₀ hd').mpr
      rw [mul_comm ((13 * N^2 : ℕ) : ℚ)]
      exact_mod_cast Nat.mul_le_mul hd hc
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; unfold N; push_cast; ring

end OddZeta.SingleRow

#lint+ docBlameThm

