module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowThree
public import OddZeta.SingleRowCenter
import Mathlib.Tactic.LinearCombination

/-! # OddZeta.SingleRowSmooth · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- A fixed clearing for the order-seven rows with delays zero or one. -/
def smooth (n : ℕ) : ℕ := 60 * (2*n).lcmUpto ^ 9

/-- Positivity of the clearing. -/
theorem smooth_pos (n : ℕ) : 0 < smooth n :=
  Nat.mul_pos (by decide) (pow_pos (Nat.lcmUpto_pos _) _)

/-- Any rational integral after multiplication by d has denominator dividing d. -/
theorem den_whole {x : ℚ} {d : ℕ} (hd : 0 < d) (h : (d : ℚ) * x ∈ whole) :
    x.den ∣ d := by
  obtain ⟨a,ha⟩ := h
  change (a:ℚ) = _ at ha
  have he : x = Rat.divInt a d := by
    rw [Rat.divInt_eq_div, Int.cast_natCast,ha,mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

/-- Individual divisors of the running lcm. -/
theorem dvd_upto {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) : m ∣ n.lcmUpto :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,hn⟩)

/-- Interval lcms in the kernel clearing lie in the indicated initial segment. -/
theorem window_upto {u l N : ℕ} (hu : 0 < u) (hl : u+l ≤ N+1) :
    window u l ∣ N.lcmUpto := by
  apply Finset.lcm_dvd
  intro i hi
  have := mem_range.mp hi
  exact dvd_upto (by omega) (by omega)

/-- The order-seven rational row itself is integral after the fixed clearing.
This also covers the smaller no-carry seed. -/
theorem smooth_row {n u : ℕ} (hu : 0 < u) (h : u ≤ n+1) :
    (smooth n : ℚ) * R 4 u n ∈ whole := by
  have h1 : common 4 u n ∣ (2*n).lcmUpto ^ 8 := by
    apply Nat.lcm_dvd
    · exact (pow_dvd_pow_of_dvd (window_upto (by omega) (by omega)) 7).trans
        (pow_dvd_pow _ (by decide : 7 ≤ 8))
    · exact pow_dvd_pow_of_dvd (window_upto hu (by omega)) _
  have h2 : n.centralBinom ∣ (2*n).lcmUpto :=
    Chebyshev.choose_dvd_lcmUpto (by omega : n ≤ 2*n)
  have hd : orderScale 4 * common 4 u n * n.centralBinom ∣ smooth n := by
    rw [smooth, pow_succ, show orderScale 4 = 60 by decide, mul_assoc]
    exact Nat.mul_dvd_mul dvd_rfl (Nat.mul_dvd_mul h1 h2)
  apply more hd
  have hr := (clears 4 n hu).2
  have he := whole.mul_mem (whole.mul_mem whole_two
    (whole.pow_mem (whole.neg_mem whole.one_mem) n)) hr
  rw [Z] at he
  rw [Nat.cast_mul]
  convert he using 1
  have hs : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by rw [← mul_pow]; simp
  linear_combination -((orderScale 4 * common 4 u n : ℕ):ℚ) * n.centralBinom * R 4 u n * hs

/-- The actual corrected denominator, for every integer correction, divides
the same smooth clearing. -/
theorem point_smooth {n e : ℕ} (hn : 0 < n) (he : e ≤ 1) (a : ℤ) :
    (point n e a).den ∣ smooth n := by
  have hn' : n ∣ (2*n).lcmUpto := dvd_upto hn (by omega)
  have hc : n.centralBinom ∣ (2*n).lcmUpto :=
    Chebyshev.choose_dvd_lcmUpto (by omega : n ≤ 2*n)
  have hg : gridSize n ∣ smooth n := by
    refine dvd_trans (dvd_mul_left _ 2) ?_
    rw [gridSize_twice,smooth, show 9 = 4+5 by decide,pow_add]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hn' _)
      (pow_dvd_pow_of_dvd hc _)) _
  apply den_whole (smooth_pos n)
  rw [point,mul_add,mul_div_left_comm]
  exact whole.add_mem (smooth_row (by omega) (by omega))
    (whole.mul_mem ⟨a,rfl⟩ (quotient_whole (gridSize_pos hn).ne' hg))

/-- The height center also divides the smooth clearing. -/
theorem center_smooth (n : ℕ) : center 7 2 n ∣ smooth n := by
  have hc : n.centralBinom ∣ (2*n).lcmUpto :=
    Chebyshev.choose_dvd_lcmUpto (by omega : n ≤ 2*n)
  rw [center,← primorial_eq_prod_primesLE,← Nat.centralBinom_eq_two_mul_choose,
    Nat.gcd_self,smooth,show 9 = (7+1)+1 by decide,pow_succ,pow_succ]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (pow_dvd_pow_of_dvd (Nat.primorial_dvd_lcmUpto _) _) hc) ((Nat.prod_primeFactors_dvd _).trans hc)) _

/-- A product of distinct primes contributes one order on its support. -/
theorem order_product {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hs p hp).ne_zero)]
  refine Eq.trans (sum_congr rfl (g := fun p => if p = q then (1:ℕ) else 0) ?_) ?_
  · intro p hp
    rw [(hs p hp).factorization,Finsupp.single_apply]
  · exact sum_ite_eq' S q (fun _ => 1)

/-- The two exact orders of the expected center on the original grid. -/
theorem center_order {n p : ℕ} [hp : Fact p.Prime] (hs : 2*n < p*p) (hh : p ≤ 2*n) :
    (center 7 2 n).factorization p = if p ≤ 2*(n%p) then 9 else 7 := by
  have hc := Nat.centralBinom_ne_zero n
  have h1 := (prime_product_pos (S := (2*n).primesLE)
    (fun _ h => Nat.prime_of_mem_primesLE h)).ne'
  have h2 := (prime_product_pos (S := n.centralBinom.primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h)).ne'
  have hv : n.centralBinom.factorization p = if p ≤ 2*(n%p) then 1 else 0 := by
    rw [Nat.factorization_def _ hp.out,central_value hs]
  rw [center,← Nat.centralBinom_eq_two_mul_choose,Nat.gcd_self,
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ h1) hc) h2, Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ h1) hc,Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    order_product (fun _ h => Nat.prime_of_mem_primesLE h),
    order_product (fun _ h => Nat.prime_of_mem_primeFactors h),
    ite_eq_left (Nat.mem_primesLE.mpr ⟨hh,hp.out⟩)]
  simp only [Nat.mem_primeFactors,hp.out.dvd_iff_one_le_factorization hc,hv]
  by_cases h : p ≤ 2*(n%p) <;> simp [h,hp.out,hc]

/-- A nonzero scaled reduction fixes the *exact* positive denominator order. -/
theorem good_exact {p d : ℕ} [hp : Fact p.Prime] {x : ℚ} (hd : 0 < d)
    (hx : Good p ((p:ℚ)^d * x)) : x.den.factorization p = d := by
  have h := hx.scaled
  have hden : p ∣ x.den := (dvd_pow_self _ hd.ne').trans hx.denominator
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hh
    exact hp.out.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hh hden)
  rw [padicValRat_def,padicValInt,multiplicity_eq_zero_of_not_dvd hnum] at h
  rw [Nat.factorization_def _ hp.out]
  omega

end OddZeta.SingleRow

#lint+ docBlameThm

