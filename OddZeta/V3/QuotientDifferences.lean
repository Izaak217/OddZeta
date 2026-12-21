module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientAxes
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientDifferences · v3.0.0

Divided differences on either parity block. The weights do not depend
on the origin or the step, including after translation by a filter tap.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {s k r : ℕ} {u : ℝ}

/-- Fixed interpolation weights for extracting the leading coefficient
on nodes 0,2,...,2k. -/
def diff (k j : ℕ) : ℝ :=
  (Lagrange.basis (range (k+1)) (fun i : ℕ => 2*(i : ℝ)) j).coeff k

/-- Action of the difference operator on a translated monomial. -/
def powerDiff (k r : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (k+1), diff k j * (2*(j : ℝ) + z) ^ r

/-- Through degree k the weight vector extracts only the leading term,
for every translate. -/
theorem powerDiff_le (hr : r ≤ k) (z : ℝ) :
    powerDiff k r z = if r = k then 1 else 0 := by
  have hv : Set.InjOn (fun i : ℕ => 2*(i : ℝ)) (range (k+1)) := by
    intro i _ j _ he
    simpa using he
  have hd : ((X + C z) ^ r).degree < ↑(range (k+1)).card := by
    rw [card_range, degree_pow, degree_X_add_C, nsmul_eq_mul, mul_one]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr)
  have he := congrArg (fun p : ℝ[X] => p.coeff k) (Lagrange.eq_interpolate hv hd)
  rw [Lagrange.interpolate_apply, finsetSum_coeff, coeff_X_add_C_pow] at he
  simp only [eval_pow, eval_add, eval_X, eval_C, coeff_C_mul] at he
  rw [powerDiff, sum_congr rfl (fun j _ => mul_comm (diff k j) _)]
  unfold diff
  rw [← he]
  rcases hr.eq_or_lt with hh|hh
  · subst r
    simp
  simp [hh.ne, Nat.choose_eq_zero_of_lt hh]

/-- Scaled translated jet. All powers of the normalized step are nonnegative. -/
def divided (s k : ℕ) (P : ℝ[X]) (u z : ℝ) : ℝ :=
  ∑ r ∈ range s, (taylor 1 P).coeff r * u ^ (r-k) * powerDiff k r z

/-- Multiplication by u^k restores the original finite difference. -/
theorem divided_eq {P : ℝ[X]} (hp : P.natDegree < s) (k : ℕ) (u z : ℝ) :
    u ^ k * divided s k P u z = ∑ j ∈ range (k+1), diff k j *
      P.eval (1 + u * (2 * (j : ℝ) + z)) := by
  have he (x : ℝ) : P.eval (1+x) = ∑ r ∈ range s, (taylor 1 P).coeff r * x ^ r := by
    rw [add_comm, ← taylor_eval, eval_eq_sum_range' (by rw [natDegree_taylor]; exact hp)]
  simp only [he, mul_sum]
  rw [sum_comm]
  rw [divided, mul_sum]
  apply sum_congr rfl
  intro r _
  have hz : u ^ k * ((taylor 1 P).coeff r * u ^ (r-k) * powerDiff k r z) =
      (taylor 1 P).coeff r * u ^ r * powerDiff k r z := by
    rcases le_or_gt k r with h|h
    · have hw : u ^ r = u ^ k * u ^ (r-k) := by rw [← pow_add, Nat.add_sub_of_le h]
      rw [hw]
      ring
    rw [powerDiff_le h.le, ite_eq_right h.ne, mul_zero, mul_zero, mul_zero]
  rw [hz, powerDiff, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

/-- The zero-spacing value is precisely the kth Taylor coefficient. -/
theorem divided_zero (hk : k < s) (P : ℝ[X]) (z : ℝ) :
    divided s k P 0 z = (taylor 1 P).coeff k := by
  rw [divided, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp [powerDiff_le (le_refl k)]
  intro r _ hr
  rcases lt_or_gt_of_ne hr with h|h
  · simp [powerDiff_le h.le, h.ne]
  simp [zero_pow (show r-k ≠ 0 by omega)]


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
