module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite projection on two reflected arithmetic progressions · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Filter ZMod
open scoped Topology ComplexConjugate

variable {e g : ℕ} [NeZero e] {z : ℂ}

/-- Finite character orthogonality for a pair of nonnegative indices. -/
theorem phase_filter (e : ℕ) [NeZero e] (g k : ℕ) :
    (∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * stdAddChar j ^ k) =
      if (k : ZMod e) = (g : ZMod e) then (e : ℂ) else 0 := by
  have he (j : ZMod e) : (stdAddChar j ^ g)⁻¹ * stdAddChar j ^ k =
      stdAddChar (j * ((k : ZMod e) - (g : ZMod e))) := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    ring
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar e), ZMod.card]
  simp only [sub_eq_zero]
  split_ifs <;> simp

/-- A nonzero frequency annihilates all constants. -/
theorem annihilate_constants (hg : 0 < g) (hge : g < e) :
    (∑ j : ZMod e, (stdAddChar j ^ g)⁻¹) = 0 := by
  have hn : (g : ZMod e) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hg hge
  simpa only [pow_zero, mul_one, Nat.cast_zero, ite_eq_right hn.symm] using phase_filter e g 0

/-- Filtering at a multiple of the period selects exactly one residue
in each block. This equality is prior to any passage to the limit. -/
theorem filter_partial (hge : g < e) (z : ℂ) (n : ℕ) :
    (∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * partialLog (z * stdAddChar j) (e * n)) =
      (e : ℂ) * ∑ k ∈ range n, z ^ (e * k + g) / ((e * k + g : ℕ) : ℂ) := by
  induction n with
  | zero => simp [partialLog]
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, mul_add, ← ih]
    simp only [partialLog, sum_range_add, mul_add, sum_add_distrib]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single g]
    · have ht : ((e * n + g : ℕ) : ZMod e) = g := by simp
      have he := phase_filter e g (e * n + g)
      rw [ite_eq_left ht] at he
      conv_rhs => rw [← he, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    · intro k hk hk'
      have ht : ((e * n + k : ℕ) : ZMod e) ≠ g := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        intro he
        apply hk'
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hk),
          Nat.mod_eq_of_lt hge] using congrArg ZMod.val he
      have he := phase_filter e g (e * n + k)
      rw [ite_eq_right ht] at he
      calc
        _ = (∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * stdAddChar j ^ (e * n + k)) *
              (z ^ (e * n + k) / ((e * n + k : ℕ) : ℂ)) := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_pow]
          ring
        _ = 0 := by rw [he, zero_mul]
    · exact fun hi => (hi (mem_range.mpr hge)).elim

/-- Averaging the ordered partial sums of twice the real logarithm produces
the positive and reflected tails with the same cutoff. -/
theorem filter_partial_pair (hg : 0 < g) (hge : g < e) (z : ℂ) (n : ℕ) :
    (∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * (partialLog (z * stdAddChar j) (e * n) +
      conj (partialLog (z * stdAddChar j) (e * n)))) =
      (e : ℂ) * ((∑ k ∈ range n, z ^ (e * k + g) / ((e * k + g : ℕ) : ℂ)) +
        ∑ k ∈ range n, (star z) ^ (e * (k + 1) - g) / ((e * (k + 1) - g : ℕ) : ℂ)) := by
  have ht := congrArg conj (filter_partial (show e - g < e by omega) z n)
  have he (k : ℕ) : e * k + (e - g) = e * (k + 1) - g := by rw [Nat.mul_succ]; omega
  simp only [map_sum, map_mul, Ordinary.conjugate_weight _ hge.le, map_div₀,
    map_pow, map_natCast, he] at ht
  rw [mul_add]
  simp_rw [mul_add (_ : ℂ), sum_add_distrib, filter_partial hge, ht]
  rfl


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
