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
/-! # OddZeta.SingleRowLucas · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel.Den

/-- Coprime digit factor appearing in the carry residue. -/
def digit (ℓ m : ℕ) : ℕ := (ℓ+m+1)*(ℓ+m).choose m

/-- One forward step in the upper binomial parameter. -/
theorem choose_forward (u n : ℕ) :
    (u+n+1)*(u+n).choose n = (u+1)*(u+1+n).choose n := by
  have h := Nat.choose_mul_succ_eq (u+n) n
  rw [show u+n+1-n=u+1 by omega] at h
  rw [show u+n+1=u+1+n by omega] at h ⊢
  rw [mul_comm,mul_comm (u+1)]
  exact h

/-- Exact backward recurrence for the fourth root of the pole product. -/
theorem factor_back (u n : ℕ) :
    factor n u = ((u:ℚ)+n+1)/u * factor n (u+1) := by
  have h : ((u:ℚ)+n+1)*(u+n).choose n = (u+1:ℚ)*(u+1+n).choose n := by
    exact_mod_cast choose_forward u n
  rw [factor,factor,Nat.cast_add,Nat.cast_one,← h]
  have ht : (u:ℚ)+n+1 ≠ 0 := by positivity
  rw [mul_inv,mul_inv,div_eq_mul_inv]
  calc
    _ = (((u:ℚ)+n+1) * ((u:ℚ)+n+1)⁻¹) * (u:ℚ)⁻¹ * ((u+n).choose n:ℚ)⁻¹ := by
      rw [mul_inv_cancel₀ ht,one_mul]
    _ = _ := by ring

variable {p ℓ m b n u j : ℕ} [hp : Fact p.Prime]

/-- The one-digit binomial in the denominator of the carry formula is a unit. -/
theorem digit_good (h : ℓ+m+1 < p) : Good p (digit ℓ m) := by
  have hs : ℓ+m < p*p := lt_of_lt_of_le (by omega : ℓ+m<p) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hp.out.one_le)
  rw [digit,Nat.cast_mul]
  refine (Good.small (by omega) h).mul (binom_good hs ?_)
  rw [Nat.mod_eq_of_lt (by omega : m<p),Nat.mod_eq_of_lt (by omega : ℓ<p)]
  omega

/-- A Lucas reduction at the next multiple of p. Both lower digits there
are b, so the lower binomial factor equals one. -/
theorem end_factor (hb : b < p) (hn : n = p*m+b) (hs : ℓ+m+1 < p) :
    Agree p ((p:ℚ)*factor n (p*(ℓ+1))) ((digit ℓ m:ℚ)⁻¹) := by
  have hd (v : ℕ) : (p*v+b)/p = v := by
    rw [add_comm,Nat.add_mul_div_left _ _ hp.out.pos,Nat.div_eq_of_lt hb,zero_add]
  have he : p*(ℓ+1)+n=p*(ℓ+1+m)+b := by rw [hn]; ring
  have ha : Agree p ((p*(ℓ+1)+n).choose n) ((ℓ+1+m).choose m) := by
    rw [he,hn]
    apply Agree.natMod
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=p) (n:=p*(ℓ+1+m)+b) (k:=p*m+b)
    rw [hd,hd,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.choose_self,one_mul] at h
    exact h
  have ht := (Agree.nat (ℓ+1)).mul ha
  rw [← Nat.cast_mul (ℓ+1) ((ℓ+1+m).choose m),← choose_forward] at ht
  have hc := ht.inv (digit_good hs)
  rw [factor,Nat.cast_mul,mul_assoc,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero),one_mul]
  exact hc

/-- The scaled fourth power at each intermediate start follows by
descending from the Lucas endpoint. The sign drops out on raising to
the fourth power. -/
theorem carry_factor (hb : b < p) (hn : n = p*m+b) (hs : ℓ+m+1 < p)
    (hu : u+b=p*(ℓ+1)) (hj : j ≤ b) :
    Agree p (((p:ℚ)*factor n (u+j))^4)
      ((((b.choose j:ℚ)/(digit ℓ m))^4)) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [hu,Nat.choose_self,Nat.cast_one,one_div]
    exact (end_factor hb hn hs).pow 4
  | of_succ j hj ih =>
    have hjb : j < b := hj
    have hd : Good p ((j:ℚ)-b) := by
      have ht := Good.minusOne.mul (Good.small (p:=p) (by omega : 0<b-j) (by omega))
      rw [Nat.cast_sub hjb.le] at ht
      convert ht using 1
      ring
    have hy : Agree p ((u+j:ℕ):ℚ) ((j:ℚ)-b) := by
      have he : ((u+j:ℕ):ℚ) = (p:ℚ)*(ℓ+1:ℕ) + j - b := by
        rw [eq_sub_iff_add_eq]
        exact_mod_cast (show u+j+b=p*(ℓ+1)+j by omega)
      rw [he]
      simpa only [zero_mul,zero_add] using
        (((Agree.prime (p:=p)).mul (Agree.nat (ℓ+1))).add (Agree.nat j)).sub (Agree.nat b)
    have hx : Agree p (((u+j:ℕ):ℚ)+n+1) ((j:ℚ)+1) := by
      have hz : Agree p (n:ℚ) (b:ℚ) := by
        rw [hn,Nat.cast_add,Nat.cast_mul]
        simpa only [zero_mul,zero_add] using
          ((Agree.prime (p:=p)).mul (Agree.nat m)).add (Agree.nat b)
      simpa only [sub_add_cancel] using (hy.add hz).add Agree.one
    have hq : (((j:ℚ)+1)/(j-b:ℚ)) * (b.choose (j+1):ℚ) = -(b.choose j:ℚ) := by
      have h := congrArg (Nat.cast (R:=ℚ)) (Nat.choose_succ_right_eq b j)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hjb.le,Nat.cast_add,Nat.cast_one] at h
      rw [div_mul_eq_mul_div,div_eq_iff hd.ne,mul_comm,h]
      ring
    rw [← Nat.add_assoc] at ih
    have ht := ((hx.div hy hd).pow 4).mul ih
    rw [factor_back (u+j),mul_left_comm]
    rw [← mul_pow,← mul_pow,← mul_div_assoc,hq,neg_div,Even.neg_pow (by decide : Even 4)] at ht
    exact ht

end OddZeta.SingleRow

#lint+ docBlameThm

