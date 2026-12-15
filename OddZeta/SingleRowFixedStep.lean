module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFixed
/-! # OddZeta.SingleRowFixedStep · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial

/-- Algebra for the reversed affine recurrence. The left index r can
vanish, in which case the prefix sum also vanishes. -/
theorem fixed_atom {F : Type*} [Field F] {a b i r w S : F}
    (ha : a ≠ 0) (hw : w ≠ 0) (hx : a+i ≠ 0)
    (hr : r=a+i+b) (hs : r=0 → S=0) :
    (1+i*a⁻¹)^4*((S+(2*r-b)*w^4)*a^3/(w*(b-r))^4) =
    (1+(b+i)*a⁻¹)^4*(S*a^3/(w*r)^4) + (2+(b+2*i)*a⁻¹) := by
  have h1 : 1+i*a⁻¹=(a+i)/a := by field_simp
  have h2 : 1+(b+i)*a⁻¹=r/a := by rw [hr]; field_simp; ring
  have h3 : 2+(b+2*i)*a⁻¹=(2*r-b)/a := by rw [hr]; field_simp; ring
  have h4 : b-r=-(a+i) := by rw [hr]; ring
  rw [h1,h2,h3,h4,mul_neg,Even.neg_pow (by decide : Even 4)]
  have hv : (r/a)^4*(S*a^3/(w*r)^4) = S/(a*w^4) := by
    rcases eq_or_ne r 0 with h | h
    · rw [hs h]; simp
    · field_simp
  rw [hv]
  field_simp

variable {p b a i h : ℕ} [hp : Fact p.Prime]

/-- Single transport equation on a fixed-b slice. -/
theorem fixed_step (ha : 0<a) (hb : b<p) (hc : p ≤ a+b) (hi : a+i<p) :
    eval (a:ZMod p)⁻¹ (fixedN p i) * fixedY p b a (i+1) =
      eval (a:ZMod p)⁻¹ (fixedD p b i) * fixedY p b a i +
      eval (a:ZMod p)⁻¹ (fixedL p b i) := by
  let r := a+i+b-p
  have hr : p+r=a+i+b := by unfold r; omega
  have hr' : (r:ZMod p)=a+i+b := by
    have h := congrArg (Nat.cast (R:=ZMod p)) hr
    push_cast at h
    simpa only [ZMod.natCast_self,zero_add] using h
  have hw : (b.choose r:ZMod p) ≠ 0 := choose_ne hb (by omega)
  have hx : (a:ZMod p)+i ≠ 0 := by
    rw [← Nat.cast_add]
    exact digit_ne (by omega) hi
  have hs : (r:ZMod p) = 0 → (carrySum p b (a+i):ZMod p)=0 := by
    intro he
    have h0 : r=0 := by
      by_contra! h
      exact digit_ne (by omega : 0<r) (by omega : r<p) he
    rw [carry_boundary (show a+i+b=p by omega)]
    simp
  have ht := congrArg (Nat.cast (R:=ZMod p)) (Nat.choose_succ_right_eq b r)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : r≤b)] at ht
  unfold fixedY
  dsimp only
  rw [show a+(i+1)+b-p=r+1 by omega,ht,fixed_increment hr]
  simp only [fixedN,fixedD,fixedL,eval_pow,eval_add,eval_mul,eval_one,eval_C,eval_X,
    eval_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact fixed_atom (digit_ne ha (by omega : a<p)) hw hx hr' hs

end OddZeta.SingleRow

#lint+ docBlameThm

