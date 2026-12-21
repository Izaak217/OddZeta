module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerOddFourier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial fractions at the odd rotations of level 2q · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


open Finset Beta

variable {q m i : ℕ}

/-- The only surviving Fourier coefficient occurs at index q−m.
The odd rotations contribute a minus sign in degree q. -/
theorem shifted_fourier (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (hi : i < q) :
    ∑ k ∈ oddRotations (2*q), root k ^ (m+i) =
      if i = q-m then -(q : ℂ) else 0 := by
  by_cases hl : m+i < q
  · rw [odd_fourier rfl hq hl,ite_eq_right (by omega : m+i ≠ 0),
      ite_eq_right (by omega : i ≠ q-m)]
  have h : m+i-q < q := by omega
  have he : (∑ k ∈ oddRotations (2*q), root k ^ (m+i)) =
      -∑ k ∈ oddRotations (2*q), root k ^ (m+i-q) := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← neg_one_mul (root k ^ (m+i-q)),← root_odd (m := q) rfl k hk,← pow_add,
      show q + (m+i-q) = m+i by omega]
  rw [he,odd_fourier rfl hq h]
  split_ifs <;> first | rfl | omega | exact neg_zero

/-- Combining geometric numerators gives exactly the numerator of
the elementary complementary integral. -/
theorem weighted_geo (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (z : ℂ) :
    ∑ k ∈ oddRotations (2*q), -(root k ^ m) * geo q (root k) z =
      (q : ℂ)*z^(m-1) := by
  simp only [geo,Finset.mul_sum,← mul_assoc,neg_mul,← pow_add]
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib,← Finset.sum_mul]
  rw [sum_eq_single_of_mem (q-m) (mem_range.mpr (by omega))]
  · rw [shifted_fourier hq hm hmq (by omega : q-m < q),ite_eq_left rfl,neg_mul,neg_neg,
      show q-1-(q-m) = m-1 by omega]
  · intro i hi hne
    rw [shifted_fourier hq hm hmq (mem_range.mp hi),ite_eq_right hne,zero_mul]

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
