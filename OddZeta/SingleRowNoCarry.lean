module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowVertical
/-! # OddZeta.SingleRowNoCarry · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

variable {p n k ℓ u r : ℕ} [hp : Fact p.Prime]

/-- At the aligned start the large order descends to the exact smaller
rational, even when the central binomial has a carry. -/
theorem aligned_descent (h : 2 < p) (hk : Good p (scale k)) (hs : 2*n < p*p)
    (hx : p*ℓ+n < p*p) : Agree p ((p:ℚ)^(k+3) * R k (p*ℓ+1) n) (R k (ℓ+1) (n/p)) := by
  have hm := upper_digit hs
  have hn := Nat.div_add_mod n p
  have hc : Cut p 1 n 0 (n/p) := by
    have ha := initial_cut p (n/p) (n%p) (Nat.mod_lt n hp.out.pos)
    rw [hn] at ha
    exact ha
  have hl : ℓ+n/p < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_add]
    omega
  rw [order_sum,order_sum k ℓ (n/p),mul_add,mul_sum]
  refine (scaled_harmonic (by omega) (by omega)).add ?_
  apply descend_sum hc (fun q => (p:ℚ)^(k+3)*dOrder k (p*ℓ+1) q) (dOrder k (ℓ+1))
  · intro q hq hqn hnd
    exact order_zero h hk hq hnd (by omega) (by omega)
  · intro l hl' hle
    exact order_reduce h hk hl' (by omega) (by omega)

/-- The horizontal step is a scaled Taylor coefficient at every degree. -/
theorem dStart_eq (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    R k (u+1) n - R k u n = coeff k (G n u) / (scale k * Z n) := by
  rw [eq_div_iff (mul_ne_zero (scale_pos k).ne' (Z_ne n)),mul_comm]
  exact step_start k n hu

/-- An interior uncarried shift does not change the scaled residue. -/
theorem start_zero (h : 2 < p) (hk : Good p (scale k)) (hs : 2*n < p*p)
    (hx : p*ℓ+1+r+n < p*p) (hr : 1+r+n%p < p) :
    Agree p ((p:ℚ)^(k+3) * (R k (p*ℓ+1+r+1) n - R k (p*ℓ+1+r) n)) 0 := by
  have hu : 0 < p*ℓ+1+r := by omega
  have hr' : (p*ℓ+1+r)%p = 1+r := by
    rw [Nat.add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : 1+r < p)]
  have h₁ : Good p ((p*ℓ+1+r : ℕ) : ℚ) := by
    rw [Nat.add_assoc]
    exact abscissa_unit (by omega) (by omega) _
  have h₂ := binom_good hx (by omega)
  have hc := G_integral hu hx h₁ h₂ k
  rw [coeff_rescale] at hc
  have hz := inv_Z_integral h hs
  have hw := ((hc.mul hz).div hk.refl hk).kill_pow (by decide : 0 < 2)
  rw [dStart_eq _ _ hu,pow_add]
  convert hw using 1
  ring

/-- Full no-carry descent for an arbitrary Taylor order and arbitrary
interior start. The two upper digits need not be equal. -/
theorem no_carry_descent (h : 2 < p) (hk : Good p (scale k)) (hs : 2*n < p*p)
    (hx : u+n < p*p) (h₁ : p*ℓ < u) (h₂ : u+n%p ≤ p*(ℓ+1)) :
    Agree p ((p:ℚ)^(k+3) * R k u n) (R k (ℓ+1) (n/p)) := by
  let d := u-(p*ℓ+1)
  have hd : p*ℓ+1+d = u := Nat.add_sub_of_le h₁
  rw [Nat.mul_add,Nat.mul_one] at h₂
  have hz : Agree p (∑ j ∈ range d,
      (p:ℚ)^(k+3) * (R k (p*ℓ+1+j+1) n - R k (p*ℓ+1+j) n)) 0 := by
    have hw : Agree p (∑ j ∈ range d,
        (p:ℚ)^(k+3) * (R k (p*ℓ+1+j+1) n - R k (p*ℓ+1+j) n))
        (∑ _ ∈ range d, (0:ℚ)) := by
      apply Agree.sum
      intro j hj
      rw [mem_range] at hj
      exact start_zero h hk hs (by omega) (by omega)
    simpa only [sum_const_zero] using hw
  have ht := sum_range_sub (fun j => R k (p*ℓ+1+j) n) d
  simp only [Nat.add_zero,hd,← Nat.add_assoc] at ht
  rw [← mul_sum,ht,mul_sub] at hz
  simpa only [sub_add_cancel,zero_add] using
    hz.add (aligned_descent (ℓ:=ℓ) h hk hs (by omega))

end OddZeta.SingleRow

#lint+ docBlameThm

