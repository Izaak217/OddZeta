module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRealGlobal
/-! # OddZeta.SingleRowErrorEscape · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel

/-- The absolute error on the correction grid tends to infinity with
the absolute correction. The stated threshold is explicit. -/
theorem error_escape {A n : ℕ} (hA : 0<A) (hn : 0<n) (k e : ℕ)
    {T : ℝ} {a : ℤ} (ha : |Witness.ray k A n e| + grid A n * T < |(a:ℝ)|) :
    T < |zetaReal (k+3) - (corrected k A e n a:ℝ)| := by
  let v := Witness.ray k A n e
  have h := abs_sub v (v - (((-1)^n*a:ℤ):ℝ))
  unfold v at h
  rw [sub_sub_cancel,← grid_distance hA hn k e a] at h
  push_cast at h
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left (ha.trans_le h)) (grid_pos hA hn).le

/-- The actual corrections attaining the least cleared error are
contained in a single finite interval determined by the zero correction. -/
theorem minimizer_bound {A n : ℕ} (hA : 0<A) (hn : 0<n) {k e : ℕ} {a : ℤ}
    (ha : least k A e n = charge k A e n a) :
    |(a:ℝ)| ≤ |Witness.ray k A n e| + grid A n * charge k A e n 0 := by
  by_contra! h
  have hu := error_escape hA hn k e h
  have hh := least_le hA hn k e 0
  rw [ha,charge] at hh
  exact hu.not_ge ((le_mul_of_one_le_left (abs_nonneg _)
    (Nat.one_le_cast.mpr (Rat.den_pos _))).trans hh)

end OddZeta.SingleRow

#lint+ docBlameThm

