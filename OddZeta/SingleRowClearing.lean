module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowNoCarry
public import OddZeta.SingleRowSmaller
import Mathlib.Tactic.LinearCombination
/-! # OddZeta.SingleRowClearing · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- The actual grid correction written with the doubled positive grid.
The sign of the integer correction is unrestricted. -/
noncomputable def corrected (k A e n : ℕ) (a : ℤ) : ℚ :=
  row k A e n + (2*a:ℚ)/base n (A*n)

/-- Identification with the original corrected point on the double grid. -/
theorem corrected_one (n e : ℕ) (a : ℤ) : corrected 4 1 e n a = point n e a := by
  rw [corrected,row,point,one_mul,base,← two_mul,← Nat.centralBinom_eq_two_mul_choose,
    grid_formula,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  congr 1
  rw [mul_pow,show (n.centralBinom:ℚ)^5=(n.centralBinom:ℚ)^4*n.centralBinom by ring]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

/-- The constant in the integer clearing is positive. -/
theorem scale_positive (k : ℕ) : 0 < orderScale k := by unfold orderScale; positivity

/-- The sharp common clearing preserves the central binomial separately.
At large primes it costs precisely one extra power when that binomial carries. -/
def sharp (k N n : ℕ) : ℕ := orderScale k * N.lcmUpto^(k+4) * n.centralBinom

/-- The coarser smooth clearing is convenient for summing discarded valuations. -/
def coarse (k N : ℕ) : ℕ := orderScale k * N.lcmUpto^(k+5)

/-- Positivity of the sharper multiple. -/
theorem sharp_pos (k N n : ℕ) : 0 < sharp k N n :=
  mul_pos (mul_pos (scale_positive _) (pow_pos (Nat.lcmUpto_pos _) _)) (Nat.centralBinom_pos _)

/-- Positivity of the coarser multiple. -/
theorem coarse_pos (k N : ℕ) : 0 < coarse k N :=
  mul_pos (scale_positive _) (pow_pos (Nat.lcmUpto_pos _) _)

/-- One further lcm power covers the central binomial. -/
theorem sharp_coarse {n N : ℕ} (h : 2*n ≤ N) (k : ℕ) : sharp k N n ∣ coarse k N := by
  rw [coarse,pow_succ,← mul_assoc,sharp]
  exact Nat.mul_dvd_mul dvd_rfl
    ((Chebyshev.choose_dvd_lcmUpto (show n ≤ 2*n by omega)).trans (Nat.lcmUpto_dvd_lcmUpto h))

/-- Clearing the actual uncorrected rational at any start. -/
theorem sharp_row {n u N : ℕ} (hu : 0 < u) (h : u+n ≤ N+1) (k : ℕ) :
    (sharp k N n : ℚ) * R k u n ∈ whole := by
  have h1 : common k u n ∣ N.lcmUpto ^ (k+4) := by
    apply Nat.lcm_dvd
    · exact (pow_dvd_pow_of_dvd (window_upto (by omega) (by omega)) (k+3)).trans
        (pow_dvd_pow _ (by omega))
    · exact pow_dvd_pow_of_dvd (window_upto hu h) _
  have hd : orderScale k * common k u n * n.centralBinom ∣ sharp k N n :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl h1) dvd_rfl
  apply more hd
  have hr := (clears k n hu).2
  have he := whole.mul_mem (whole.mul_mem whole_two
    (whole.pow_mem (whole.neg_mem whole.one_mem) n)) hr
  rw [Z] at he
  rw [Nat.cast_mul]
  convert he using 1
  have hs : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by rw [← mul_pow]; simp
  linear_combination -((orderScale k * common k u n : ℕ):ℚ) * n.centralBinom * R k u n * hs

/-- The initial grid divides the sharper multiple even after increasing N. -/
theorem sharp_base {n y N : ℕ} (hy : 0 < y) (h : y+n ≤ N) (k : ℕ) :
    base n y ∣ sharp k N n := by
  have hy' : y * (n+y).choose n ∣ N.lcmUpto := by
    rw [Nat.choose_symm_add]
    exact (Chebyshev.mul_choose_dvd_lcmUpto hy.ne' (by omega)).trans
      (Nat.lcmUpto_dvd_lcmUpto (by omega))
  rw [base,← two_mul,← Nat.centralBinom_eq_two_mul_choose,sharp,mul_comm _ n.centralBinom]
  exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
    ((pow_dvd_pow_of_dvd hy' 4).trans (pow_dvd_pow _ (by omega))) _)

/-- The reduced denominator of the correction alone divides the doubled grid. -/
theorem correction_dvd {n y : ℕ} (hy : 0 < y) (a : ℤ) :
    ((2*a:ℚ)/base n y).den ∣ base n y := by
  have hb := base_pos n hy
  apply den_whole hb
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')]
  exact whole.mul_mem whole_two ⟨a,rfl⟩

/-- Exact divisibility for each corrected reduced denominator. -/
theorem sharp_corrected {A n e N : ℕ} (hA : 0 < A) (hn : 0 < n)
    (h : (A+1)*n+e ≤ N) (k : ℕ) (a : ℤ) :
    (corrected k A e n a).den ∣ sharp k N n := by
  have hy : 0 < A*n := by positivity
  rw [Nat.succ_mul] at h
  apply den_whole (sharp_pos k N n)
  rw [corrected,row,mul_add,mul_div_left_comm]
  exact whole.add_mem (sharp_row (by omega) (by omega) k)
    (whole.mul_mem (whole.mul_mem whole_two ⟨a,rfl⟩)
      (quotient_whole (base_pos n hy).ne' (sharp_base hy (by omega) _)))

/-- The exact center divides the same coarse multiple. -/
theorem coarse_center {A n N : ℕ} (hA : 0 < A) (h : (A+1)*n ≤ N) (k : ℕ) :
    center (k+3) (A+1) n ∣ coarse k N := by
  have h2 : 2*n ≤ (A+1)*n := Nat.mul_le_mul_right _ (by omega)
  have ht := Nat.lcmUpto_dvd_lcmUpto h
  have hc : n.centralBinom ∣ N.lcmUpto :=
    (Chebyshev.choose_dvd_lcmUpto (show n ≤ 2*n by omega)).trans
      (Nat.lcmUpto_dvd_lcmUpto (h2.trans h))
  rw [center,← primorial_eq_prod_primesLE,coarse,pow_succ,pow_succ]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (pow_dvd_pow_of_dvd ((Nat.primorial_dvd_lcmUpto _).trans ht) _)
    ((Chebyshev.choose_dvd_lcmUpto (by omega)).trans ht))
    ((Nat.prod_primeFactors_dvd _).trans ((Nat.gcd_dvd_right _ _).trans hc))) _

end OddZeta.SingleRow

#lint+ docBlameThm

