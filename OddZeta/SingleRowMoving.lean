module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMeanRows
/-! # OddZeta.SingleRowMoving · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- Correction on the original double grid with the start now arbitrary. -/
noncomputable def moving (k n N : ℕ) (a : ℤ) : ℚ := R k N n + (2*a:ℚ)/base n n

/-- Exact reindexing as a nonnegative delay. -/
theorem moving_eq {n N : ℕ} (h : n≤N) (k : ℕ) (a : ℤ) :
    moving k n N a = corrected k 1 (N-n) n a := by
  rw [corrected,row,one_mul,Nat.add_sub_of_le h,moving]

/-- Clearing the corrected denominator without imposing any bounded-delay
restriction. -/
theorem moving_coarse {n N : ℕ} (hn : 0<n) (hl : n≤N) (k : ℕ) (a : ℤ) :
    (moving k n N a).den ∣ coarse k (N+n) := by
  rw [moving_eq hl]
  exact (sharp_corrected one_pos hn (by omega : (1+1)*n+(N-n) ≤ N+n) k a).trans
    (sharp_coarse (by omega) k)

/-- Clearing the moving center by the same smooth denominator. -/
theorem numCenter_coarse {M n : ℕ} (hm : n≤M) (k : ℕ) :
    numCenter (k+3) M n ∣ coarse k M := by
  rw [numCenter,← primorial_eq_prod_primesLE,coarse,pow_succ,pow_succ]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (pow_dvd_pow_of_dvd (Nat.primorial_dvd_lcmUpto _) _)
    (Chebyshev.choose_dvd_lcmUpto hm))
    ((Nat.prod_primeFactors_dvd _).trans ((Nat.gcd_dvd_left _ _).trans
      (Chebyshev.choose_dvd_lcmUpto hm)))) _

/-- Entire discarded-prime cost for arbitrary start and original grid. -/
theorem moving_weight {n N : ℕ} (hn : 0<n) (hl : n≤N) (k : ℕ) (a : ℤ) (S : Finset ℕ) :
    (∑ p ∈ S, gap (moving k n N a).den (numCenter (k+3) (N+n) n) p * log p) ≤
      log (orderScale k) + ((k:ℝ)+5) *
        (mass S + (Chebyshev.psi (N+n:ℕ) - Chebyshev.theta (N+n:ℕ))) := by
  have h1 := order_weight (scale_positive k) S
  have h2 := lcm_weight (N+n) S
  have hq := moving_coarse hn hl k a
  have hw := numCenter_coarse (by omega : n≤N+n) k
  calc
    _ ≤ ∑ p ∈ S, (((orderScale k).factorization p : ℝ) * log p +
        ((k:ℝ)+5) * (((N+n).lcmUpto.factorization p : ℝ) * log p)) := by
      refine sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_right (gap_le (coarse_pos k (N+n)) hq hw p)
        (log_natCast_nonneg p)).trans_eq ?_
      rw [coarse,Nat.factorization_mul (scale_positive k).ne'
        (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),Finsupp.add_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul]
      push_cast
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add ((le_add_of_nonneg_right (mass_nonneg _)).trans h1)
        (mul_le_mul_of_nonneg_left h2 (by positivity))

variable {p n N k : ℕ} [hp : Fact p.Prime]

/-- Exact factorization of the center in the one-digit range. -/
theorem numCenter_on (hn : n≤N) (h : N+n < p*p) (hh : p ≤ N+n) (k : ℕ) :
    (numCenter (k+3) (N+n) n).factorization p =
      if p ≤ n%p+N%p then k+(4+n.centralBinom.factorization p) else k+3 := by
  let b := (N+n).choose n
  let d := Nat.gcd b n.centralBinom
  have hc := Nat.centralBinom_ne_zero n
  have hb : b ≠ 0 := Nat.choose_ne_zero (by omega)
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb)).ne'
  have h1 := (prime_product_pos (S := (N+n).primesLE)
    (fun _ hp => Nat.prime_of_mem_primesLE hp)).ne'
  have h2 := (prime_product_pos (S := d.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)).ne'
  have hv : b.factorization p = if p ≤ n%p+N%p then 1 else 0 := by
    rw [Nat.factorization_def _ hp.out]
    unfold b
    rw [binom_value h]
  have hh' : p ∈ d.primeFactors ↔ 1 ≤ b.factorization p ∧ 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.mem_primeFactors, and_iff_right hp.out, and_iff_left hd]
    exact Nat.dvd_gcd_iff.trans ((hp.out.dvd_iff_one_le_factorization hb).and
      (hp.out.dvd_iff_one_le_factorization hc))
  have hcap := central_cap (by omega : 2*n<p*p)
  change (((∏ q ∈ (N+n).primesLE, q)^(k+3) * b) *
    ∏ q ∈ d.primeFactors, q).factorization p = _
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ h1) hb) h2,Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ h1) hb,Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    order_product (fun _ h => Nat.prime_of_mem_primesLE h),
    order_product (fun _ h => Nat.prime_of_mem_primeFactors h),
    ite_eq_left (Nat.mem_primesLE.mpr ⟨hh,hp.out⟩)]
  simp only [hh',hv]
  split_ifs <;> omega

end OddZeta.SingleRow

#lint+ docBlameThm

