module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowUncrossed
import Mathlib.Tactic.LinearCombination
/-! # OddZeta.SingleRowUnitTransfer · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p A n h e j y i t : ℕ} [hp : Fact p.Prime]

/-- Exact valuation is equivalent here to removing a power of p and
retaining a rational unit. -/
theorem exact_unit {v d : ℕ} (hv : 0<v) (hd : v.factorization p = d) :
    Good p ((v:ℚ)/(p:ℚ)^d) := by
  have h₁ := (hp.out.pow_dvd_iff_le_factorization hv.ne').mpr hd.ge
  obtain ⟨w,hw⟩ := h₁
  have h₂ : ¬p ∣ w := by
    intro h
    have h₃ : p^(d+1) ∣ v := by
      rw [hw,pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    have h₄ := (hp.out.pow_dvd_iff_le_factorization hv.ne').mp h₃
    omega
  have hp' := hp.out.pos
  rw [hw,Nat.cast_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (by positivity)]
  exact Good.nat h₂

/-- All native denominators have the same exact p-order, including
those belonging to the intermediate starts. -/
theorem Uncrossed.grid_part (ha : Uncrossed p A n h e) (hA : 0<A) (hn : 0<n)
    (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p)
    (hj : NativeInterval A n h e j y) :
    Good p ((base j y : ℚ) / (p:ℚ)^(4+n.centralBinom.factorization p)) := by
  have hy := (Nat.mul_pos hA hn).trans_le hj.start
  have h₁ : 2*(n+h) < p*p :=
    (Nat.mul_le_mul_right _ (by omega : 2≤A+1)).trans_lt (by omega)
  have h₂ := hj.hi
  have h₃ := hj.stop
  obtain ⟨_,_,h₄,h₅⟩ := ha.stable hp.out.pos hc hj
  have h₆ : y+j < p*p := by rw [Nat.succ_mul] at hs; omega
  apply exact_unit (base_pos j hy)
  rw [base_order hy h₅ h₆,ite_eq_left h₄,carry_index (show 2*j < p*p by omega),
    carry_index (show 2*n < p*p by omega)]
  have he := ha.central_iff hp.out.pos hj.lo hj.hi
  split_ifs <;> omega

/-- The initial grid, with no shift, is covered by the same argument. -/
theorem Uncrossed.initial_part (ha : Uncrossed p A n h e) (hA : 0<A) (hn : 0<n)
    (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p) :
    Good p ((base n (A*n) : ℚ) / (p:ℚ)^(4+n.centralBinom.factorization p)) := by
  exact ha.grid_part hA hn hs hc ⟨le_rfl,by omega,le_rfl,by rw [Nat.mul_add]; omega⟩

/-- The rational conversion factor at one step, before any integer clearing. -/
def rawTransfer (A n e i t : ℕ) : ℚ :=
  (base n (A*n) : ℚ) / ((base (n+i) (A*(n+i)+e+t) * (4*(n+i)+2) : ℕ) : ℚ)

/-- In the four uncrossed intervals the conversion factor itself is a unit,
without excluding prime factors of any extra clearing integer. -/
theorem Uncrossed.raw_unit (ha : Uncrossed p A n h e) (hA : 0<A) (hn : 0<n)
    (hp' : 2<p) (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p)
    (hi : i<h) (ht : t≤A) : Good p (rawTransfer A n e i t) := by
  have h₁ := ha.initial_part hA hn hs hc
  have h₂ := ha.grid_part hA hn hs hc (native_interval hi ht n e)
  have h₃ := (h₁.div h₂).div (Good.nat (ha.linear hp' hi))
  rw [div_div_div_cancel_right₀ (by positivity),div_div] at h₃
  rw [rawTransfer,Nat.cast_mul]
  exact h₃

end OddZeta.SingleRow

#lint+ docBlameThm

