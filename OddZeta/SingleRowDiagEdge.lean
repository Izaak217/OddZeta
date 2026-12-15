module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowDiagPoly
import Mathlib.Tactic.LinearCombination
/-! # OddZeta.SingleRowDiagEdge · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial

variable {p e h i : ℕ} [hp : Fact p.Prime]

/-- Special point separating the final summand from all earlier terms.
For a gap h+1 it equals 1/2−(h+1). -/
noncomputable def edge (p h : ℕ) [Fact p.Prime] : ZMod p := -1/2-h

/-- Twice the terminal coordinate plus one vanishes. -/
theorem edge_eq (h : ℕ) (hp' : 13<p) :
    2*(edge p h + h)+1 = 0 := by
  have ht : (2:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using digit_ne (by decide : 0<2) (by omega : 2<p)
  rw [edge,sub_add_cancel]
  field_simp
  ring

/-- The terminal denominator vanishes at the special point. -/
theorem edge_den (h : ℕ) (hp' : 13<p) :
    eval (edge p h) (diagD p h) = 0 := by
  simp [diagD,edge_eq h hp']

/-- The terminal quadratic is x² or 13x² where x = −1/2. -/
theorem edge_last (h : ℕ) (hp' : 13<p) (he : e ≤ 1) :
    eval (edge p h) (diagL p e h) ≠ 0 := by
  let x := edge p h+(h:ZMod p)
  have ht : 2*x+1 = 0 := edge_eq h hp'
  have hx : x ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_add] at ht
    exact one_ne_zero ht
  have hy : x+1 = -x := by linear_combination ht
  have hz : 4*x+2=0 := by linear_combination 2*ht
  have h₄ : (4:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using digit_ne (by decide : 0<4) (by omega : 4<p)
  have h₁₃ : (13:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using digit_ne (by decide : 0<13) hp'
  have h₁₆ : (16:ZMod p) ≠ 0 := by
    rw [show (16:ZMod p)=4^2 by ring]
    exact pow_ne_zero _ h₄
  by_cases he' : e=0
  · subst e
    have hq : 2*x^2+6*(x+1)*x+5*(x+1)^2 = x^2 := by rw [hy]; ring
    simp only [diagL,↓reduceIte,eval_add,eval_mul,eval_pow,eval_C,eval_X,
      eval_ofNat,eval_one,Nat.cast_zero,add_zero]
    change 16*(2*x+1)^4*(4*x+2)*(x+2*x)*4+16*x^4*(2*x^2+6*(x+1)*x+5*(x+1)^2)*4 ≠ 0
    rw [hz,mul_zero,zero_mul,zero_mul,zero_add,hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁₆ (pow_ne_zero _ hx)) (pow_ne_zero _ hx)) h₄
  · have he'' : e=1 := by omega
    subst e
    have hq : 2*(x+1)^2+6*(x+1)*(x+1)+5*(x+1)^2 = 13*x^2 := by rw [hy]; ring
    simp only [diagL,one_ne_zero,↓reduceIte,eval_add,eval_mul,eval_pow,eval_C,eval_X,
      eval_ofNat,eval_one,Nat.cast_one]
    change 16*x^4*(4*x+2)*(x+2*(x+1))*4+x^4*(2*(x+1)^2+6*(x+1)*(x+1)+5*(x+1)^2)*4 ≠ 0
    rw [hz,mul_zero,zero_mul,zero_mul,zero_add,hq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (mul_ne_zero h₁₃ (pow_ne_zero _ hx))) h₄

/-- None of the earlier numerator factors vanishes at the special point. -/
theorem edge_num (hp' : 13<p) (hh : 2*(h+1)+1<p) (hi : i<h) :
    eval (edge p h) (diagN p i) ≠ 0 := by
  let x := edge p h+(i:ZMod p)
  have ht := edge_eq h hp'
  have hx : x ≠ 0 := by
    intro h0
    have he := digit_ne (by omega : 0<2*(h-i)+1) (by omega : 2*(h-i)+1<p)
    apply he
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_one,Nat.cast_ofNat]
    unfold x at h0
    linear_combination ht - 2*h0
  have hy : x+1 ≠ 0 := by
    intro h0
    have he := digit_ne (by omega : 0<2*(h-i)-1) (by omega : 2*(h-i)-1<p)
    apply he
    rw [Nat.cast_sub (by omega : 1≤2*(h-i)),Nat.cast_mul,Nat.cast_sub hi.le,
      Nat.cast_one,Nat.cast_ofNat]
    unfold x at h0
    linear_combination ht - 2*h0
  simp only [diagN,eval_mul,eval_neg,eval_pow,eval_add,eval_C,eval_X,eval_one]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hx)) hy

/-- The residue polynomial is genuinely nonzero for every required prime. -/
theorem diag_nonzero (hp' : 13<p) (hh : 2*(h+1)+1<p) (he : e ≤ 1) :
    diagPoly p e (h+1) ≠ 0 := by
  intro hn
  have ht := congrArg (eval (edge p h)) hn
  rw [diagPoly,transport,eval_add,eval_mul,eval_mul,eval_prod,edge_den h hp',
    zero_mul,zero_add,eval_zero] at ht
  exact mul_ne_zero (edge_last h hp' he) (prod_ne_zero_iff.mpr
    (fun _ hi => edge_num hp' hh (mem_range.mp hi))) ht

end OddZeta.SingleRow

#lint+ docBlameThm

