module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusShift
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Recovering polynomial factors of generalized waves · v3.0.0

After removal of a nonzero geometric progression the generalized
eigenvector is killed by a finite forward difference. The Newton
expansion thus has a fixed finite cutoff for all natural inputs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

open Finset fwdDiff

/-- Removing a geometric factor converts a shifted generalized
eigenvalue operator to the ordinary forward difference. -/
theorem weighted_delta (a : K) (f : ℕ → K) (k n : ℕ) :
    ((delta a)^k) (fun j => a^j * f j) n = a^(n+k) * (Δ_[1]^[k] f) n := by
  induction k generalizing n with
  | zero => rw [pow_zero,one_apply_eq_self,Nat.add_zero,Function.iterate_zero,id_eq]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply']
    change ((delta a)^k) (fun j => a^j * f j) (n+1) -
      a * ((delta a)^k) (fun j => a^j * f j) n =
      a^(n+(k+1)) * ((Δ_[1]^[k] f) (n+1) - (Δ_[1]^[k] f) n)
    rw [ih,ih,mul_sub,Nat.add_assoc,Nat.add_comm 1 k,← Nat.add_assoc,pow_succ']
    exact congrArg _ (mul_assoc ..).symm

/-- A vanishing difference forces all higher differences to vanish. -/
theorem difference_cut {f : ℕ → K} {m : ℕ} (h : Δ_[1]^[m] f = 0) {k : ℕ} (hk : m ≤ k) :
    Δ_[1]^[k] f = 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih =>
    rw [Function.iterate_succ_apply',ih]
    exact funext fun _ => sub_self (0 : K)

/-- The upper summation bound depends only on the vanishing
difference and is independent of the evaluation argument. -/
theorem difference_sum {f : ℕ → K} {m : ℕ} (h : Δ_[1]^[m] f = 0) (n : ℕ) :
    f n = ∑ k ∈ range m, n.choose k • (Δ_[1]^[k] f) 0 := by
  have he := shift_eq_sum_fwdDiff_iter 1 f n 0
  rw [smul_eq_mul,mul_one,zero_add] at he
  rw [he]
  rcases le_total m (n+1) with hm|hn
  · symm
    refine sum_subset (range_mono hm) fun k _ hk => ?_
    rw [difference_cut h (not_lt.mp (mt mem_range.mpr hk)),Pi.zero_apply,smul_zero]
  · refine sum_subset (range_mono hn) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (not_lt.mp (mt mem_range.mpr hk)),zero_smul]

/-- Integral binomial coefficients are values of the normalized
falling factorial polynomial over every field of characteristic zero. -/
theorem binomial_eval [CharZero K] (n k : ℕ) :
    (C (k.factorial : K)⁻¹ * descPochhammer K k).eval (n : K) = n.choose k := by
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,inv_mul_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero k

/-- A sequence killed by a forward difference is polynomial. -/
theorem interpolate [CharZero K] {f : ℕ → K} {m : ℕ} (h : Δ_[1]^[m] f = 0) :
    ∃ p : K[X], ∀ n : ℕ, f n = p.eval (n : K) := by
  refine ⟨∑ k ∈ range m, C ((Δ_[1]^[k] f) 0) *
    (C (k.factorial : K)⁻¹ * descPochhammer K k),fun n => ?_⟩
  rw [difference_sum h n,eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul,eval_C,binomial_eval,nsmul_eq_mul,mul_comm]

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
