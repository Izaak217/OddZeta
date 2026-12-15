module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowClearing
/-! # OddZeta.SingleRowOrders · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p A n N k : ℕ} [hp : Fact p.Prime]

/-- A uniform cap for the order of the central binomial. -/
theorem central_cap (h : 2*n < p*p) : n.centralBinom.factorization p ≤ 1 := by
  rw [Nat.factorization_def _ hp.out,central_value h]
  split <;> omega

/-- Factorization of the initial doubled grid at primes away from the
initial start, retaining the carry in each binomial separately. -/
theorem base_order {y : ℕ} (hy : 0 < y) (hd : ¬p ∣ y) (h : y+n < p*p) :
    (base n y).factorization p = n.centralBinom.factorization p +
      4*(if p ≤ n%p+y%p then 1 else 0) := by
  have hg : (y+n).choose n ≠ 0 := Nat.choose_ne_zero (by omega)
  have ht : ((y+n).choose n).factorization p = if p ≤ n%p+y%p then 1 else 0 := by
    rw [Nat.factorization_def _ hp.out,binom_value h]
  rw [base,← two_mul,← Nat.centralBinom_eq_two_mul_choose,add_comm n y,
    Nat.factorization_mul (Nat.centralBinom_ne_zero _)
      (pow_ne_zero _ (mul_ne_zero hy.ne' hg)),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_mul hy.ne' hg,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,zero_add,ht]

/-- Exact factorization of the center in the one-digit range. -/
theorem center_on (hA : 0 < A) (h : (A+1)*n < p*p) (hh : p ≤ (A+1)*n) (k : ℕ) :
    (center (k+3) (A+1) n).factorization p =
      if p ≤ n%p+(A*n)%p then k+(4+n.centralBinom.factorization p) else k+3 := by
  let b := ((A+1)*n).choose n
  let d := Nat.gcd b n.centralBinom
  have hc := Nat.centralBinom_ne_zero n
  have hb : b ≠ 0 := Nat.choose_ne_zero (Nat.le_mul_of_pos_left _ (by omega))
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb)).ne'
  have h1 := (prime_product_pos (S := ((A+1)*n).primesLE)
    (fun _ hp => Nat.prime_of_mem_primesLE hp)).ne'
  have h2 := (prime_product_pos (S := d.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)).ne'
  have hv : b.factorization p = if p ≤ n%p+(A*n)%p then 1 else 0 := by
    rw [Nat.factorization_def _ hp.out]
    unfold b
    rw [Nat.succ_mul,binom_value (by rwa [Nat.succ_mul] at h)]
  have hh' : p ∈ d.primeFactors ↔ 1 ≤ b.factorization p ∧ 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.mem_primeFactors, and_iff_right hp.out, and_iff_left hd]
    exact Nat.dvd_gcd_iff.trans ((hp.out.dvd_iff_one_le_factorization hb).and
      (hp.out.dvd_iff_one_le_factorization hc))
  have hcap := central_cap ((Nat.mul_le_mul_right n (by omega : 2 ≤ A+1)).trans_lt h)
  change (((∏ q ∈ ((A+1)*n).primesLE, q)^(k+3) * b) *
    ∏ q ∈ d.primeFactors, q).factorization p = _
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ h1) hb) h2,Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ h1) hb,Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    order_product (fun _ h => Nat.prime_of_mem_primesLE h),
    order_product (fun _ h => Nat.prime_of_mem_primeFactors h),
    ite_eq_left (Nat.mem_primesLE.mpr ⟨hh,hp.out⟩)]
  simp only [hh',hv]
  split_ifs <;> omega

/-- The extra lcm in the smooth majorant allows a universal order cap,
including primes outside the smaller unshifted support. -/
theorem coarse_cap (hb : orderScale k < p) (hs : N < p*p) :
    (coarse k N).factorization p ≤ k+5 ∧ (N < p → (coarse k N).factorization p = 0) := by
  have ht : p.log N < 2 := Nat.log_lt_of_lt_pow' (by decide) (by rwa [sq])
  rw [coarse,Nat.factorization_mul (scale_positive k).ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt (scale_positive k) hb),Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.factorization_lcmUpto _ hp.out,zero_add]
  exact ⟨mul_le_of_le_one_right (Nat.zero_le _) (by omega),fun h => by rw [Nat.log_of_lt h,mul_zero]⟩

/-- At a carried prime the sharp multiple supplies exactly the needed
upper bound, regardless of any cancellations in the corrected rational. -/
theorem sharp_cap (hb : orderScale k < p) (hs : N < p*p) (n : ℕ) :
    (sharp k N n).factorization p ≤ k+(4+n.centralBinom.factorization p) := by
  have ht : p.log N < 2 := Nat.log_lt_of_lt_pow' (by decide) (by rwa [sq])
  have hpow := pow_ne_zero (k+4) (Nat.lcmUpto_ne_zero N)
  rw [sharp,Nat.factorization_mul (mul_ne_zero (scale_positive k).ne' hpow)
    (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
    Nat.factorization_mul (scale_positive k).ne' hpow,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (scale_positive k) hb),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_lcmUpto _ hp.out,
    zero_add,← Nat.add_assoc]
  exact Nat.add_le_add_right (mul_le_of_le_one_right (Nat.zero_le _) (by omega)) _

/-- Any integer correction vanishes at every exponent above the order
of the doubled grid. -/
theorem correction_neutral {y s : ℕ} (hy : 0 < y) (hs : (base n y).factorization p < s)
    (a : ℤ) : Agree p ((p:ℚ)^s * ((2*a:ℚ)/base n y)) 0 := by
  apply lower_order
  exact fun hd => hs.not_ge ((hp.out.pow_dvd_iff_le_factorization (base_pos n hy).ne').mp
    (hd.trans (correction_dvd hy a)))

end OddZeta.SingleRow

#lint+ docBlameThm

