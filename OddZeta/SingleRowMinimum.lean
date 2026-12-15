module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRates
/-! # OddZeta.SingleRowMinimum · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel

/-- Denominator times absolute error for an actual integer correction. -/
noncomputable def charge (k A e n : ℕ) (a : ℤ) : ℝ :=
  ((corrected k A e n a).den:ℝ) * |zetaReal (k+3) - (corrected k A e n a:ℝ)|

/-- Least cleared error on the positive grid. -/
noncomputable def least (k A e n : ℕ) : ℝ := ⨅ a : ℤ, charge k A e n a

/-- The change of sign is an involution. -/
theorem sign_twice (n : ℕ) (a : ℤ) : (-1)^n*((-1)^n*a) = a := by
  rw [← mul_assoc,← mul_pow]
  simp

/-- Exact scaled absolute error with a signed correction. -/
theorem signed_distance {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (k e : ℕ) (a : ℤ) :
    grid A n * |zetaReal (k+3) - (corrected k A e n ((-1)^n*a):ℝ)| =
      |Witness.ray k A n e - a| := by
  have hg : (Witness.signedGrid A n:ℝ) ≠ 0 := by
    exact abs_pos.mp ((grid_pos hA hn).trans_eq (grid_abs A n).symm)
  rw [← grid_abs,← abs_mul,corrected_signed,Witness.ray,Rat.cast_add,Rat.cast_div,
    Rat.cast_intCast,← sub_sub,mul_sub,mul_div_cancel₀ _ hg]

/-- Exact scaled absolute error in the original unsigned family. -/
theorem grid_distance {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (k e : ℕ) (a : ℤ) :
    grid A n * |zetaReal (k+3) - (corrected k A e n a:ℝ)| =
      |Witness.ray k A n e - ((-1)^n*a:ℤ)| := by
  simpa only [sign_twice] using signed_distance hA hn k e ((-1)^n*a)

/-- Every correction costs at least its underlying phase distance
after multiplication by the grid. -/
theorem phase_lower {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (k e : ℕ) (a : ℤ) :
    |Witness.ray k A n e - ((-1)^n*a:ℤ)| ≤ grid A n * charge k A e n a := by
  rw [← grid_distance hA hn,charge]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr (Rat.den_pos _)))
    (grid_pos hA hn).le

/-- Existence of the minimum, including the possibility of an exact
integer phase. A single finite sublevel interval suffices. -/
theorem least_attained {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (k e : ℕ) :
    ∃ a : ℤ, least k A e n = charge k A e n a ∧
      ∀ z : ℤ, charge k A e n a ≤ charge k A e n z := by
  let t := Witness.ray k A n e
  let f := charge k A e n
  obtain ⟨N,hN⟩ := exists_nat_gt (|t| + grid A n * f 0)
  let S := Icc (-(N:ℤ)) (N:ℤ)
  have h0 : (0:ℤ) ∈ S := mem_Icc.mpr ⟨by omega,by omega⟩
  have hs : ∀ z : ℤ, f z ≤ f 0 → z ∈ S := by
    intro z hz
    have h1 := (phase_lower hA hn k e z).trans
      (mul_le_mul_of_nonneg_left hz (grid_pos hA hn).le)
    have h2 : |(((-1)^n*z:ℤ):ℝ)| ≤ |t| + grid A n * f 0 := by
      have hh := abs_sub t (t - (((-1)^n*z:ℤ):ℝ))
      rw [sub_sub_cancel] at hh
      exact hh.trans (add_le_add le_rfl h1)
    push_cast at h2
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h2
    have h3 : |z| < (N:ℤ) := by exact_mod_cast h2.trans_lt hN
    exact mem_Icc.mpr (abs_le.mp h3.le)
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image f ⟨0,h0⟩
  have hm (z : ℤ) : f a ≤ f z := by
    rcases le_total (f z) (f 0) with h | h
    · exact hmin z (hs z h)
    exact (hmin _ h0).trans h
  exact ⟨a,(show IsLeast (Set.range f) (f a) from
    ⟨⟨a,rfl⟩,by rintro _ ⟨z,rfl⟩; exact hm z⟩).isGLB.ciInf_eq,hm⟩

/-- A minimum is a lower bound for every actual correction. -/
theorem least_le {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (k e : ℕ) (a : ℤ) :
    least k A e n ≤ charge k A e n a := by
  obtain ⟨z,hz,ht⟩ := least_attained hA hn k e
  exact hz.le.trans (ht a)

end OddZeta.SingleRow

#lint+ docBlameThm

