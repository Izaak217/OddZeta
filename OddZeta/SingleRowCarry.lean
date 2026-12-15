module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCarryStep
/-! # OddZeta.SingleRowCarry · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p k n N m ℓ a b : ℕ} [hp : Fact p.Prime]

/-- The sum of the start steps from the boundary gives the residue
before cancelling the central carry. -/
theorem carry_total (hk : k+2 < p) (hb : b < p) (ha : a < p)
    (hn : n=p*m+b) (hN : N=p*ℓ+a) (hc : p ≤ a+b)
    (hs : 2*n < p*p) (hx : N+n < p*p) :
    Agree p (scale k*Z n*(p:ℚ)^(k+4)*R k N n)
      (seed k ℓ (m+1) / (digit ℓ m:ℚ)^4 * carrySum p b a) := by
  have hl : ℓ+m+1 < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  let u := p*(ℓ+1)-b
  have hu : u+b=p*(ℓ+1) := by unfold u; rw [Nat.mul_add,Nat.mul_one]; omega
  have hfix : u+(a+b-p)=N := by rw [Nat.mul_add,Nat.mul_one] at hu; omega
  have h₀ := scale_unit hk
  have hr := (no_carry_descent (u:=u) (ℓ:=ℓ) (by omega) h₀ hs (by omega)
    (by rw [Nat.mul_add,Nat.mul_one] at hu; omega)
    (by rw [hn,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,hu])).left.kill
  have hZ : Agree p (Z n) (Z n) := by
    rw [Z]
    exact ((Good.minusOne.pow n).refl.mul (Agree.nat _)).div (Good.two (by omega)).refl
      (Good.two (by omega))
  have hz : Agree p (scale k*Z n*(p:ℚ)^(k+4)*R k u n) 0 := by
    rw [show k+4=k+3+1 by omega,pow_succ',mul_assoc,mul_assoc]
    simpa only [mul_zero,mul_assoc] using (h₀.refl.mul hZ).mul hr
  have ht : Agree p (∑ j ∈ range (a+b-p),
      scale k*Z n*(p:ℚ)^(k+4)*(R k (u+j+1) n-R k (u+j) n))
      (∑ j ∈ range (a+b-p), seed k ℓ (m+1)/(digit ℓ m:ℚ)^4*carryTerm b j) := by
    apply Agree.sum
    intro j hj
    rw [mem_range] at hj
    exact carry_step k hb hn hl hu (by omega)
  have hd := sum_range_sub (fun j => R k (u+j) n) (a+b-p)
  simp only [Nat.add_zero,hfix,← Nat.add_assoc] at hd
  rw [← mul_sum,hd,mul_sub,← mul_sum,← Int.cast_sum] at ht
  simpa only [sub_add_cancel,add_zero,carrySum] using ht.add hz

/-- Under the single-digit size condition, the central valuation is
the indicator of the carry 2b≥p. -/
theorem carry_index (hs : 2*n < p*p) :
    n.centralBinom.factorization p = if p ≤ 2*(n%p) then 1 else 0 := by
  rw [Nat.factorization_def _ hp.out,central_value hs]

/-- Dividing the endpoint factor by its single central carry gives a unit. -/
theorem carry_unit (hk : k+2 < p) (hs : 2*n < p*p) :
    Good p (scale k*(Z n / (p:ℚ)^n.centralBinom.factorization p)) := by
  apply (scale_unit hk).mul
  rw [carry_index hs]
  split
  · rw [pow_one]
    exact Z_quotient (by omega) hs (by assumption)
  · rw [pow_zero,div_one]
    exact Z_unit (by omega) hs (by omega)

/-- The exact carry formula, including p-integrality of the unweighted
scaled rational. The convention in the paper is s = k+3. -/
theorem carry_residue (hk : k+2 < p) (hb : b < p) (ha : a < p)
    (hn : n=p*m+b) (hN : N=p*ℓ+a) (hc : p ≤ a+b)
    (hs : 2*n < p*p) (hx : N+n < p*p) :
    let c := n.centralBinom.factorization p
    let x := (p:ℚ)^(k+4+c)*R k N n
    Agree p x x ∧ Agree p (scale k*(Z n/(p:ℚ)^c)*x)
      (seed k ℓ (m+1)*carrySum p b a/(digit ℓ m:ℚ)^4) := by
  dsimp only
  have hv := carry_unit hk hs
  have he := carry_total hk hb ha hn hN hc hs hx
  rw [div_mul_eq_mul_div] at he
  have heq : scale k*(Z n/(p:ℚ)^n.centralBinom.factorization p)*
      ((p:ℚ)^(k+4+n.centralBinom.factorization p)*R k N n) =
      scale k*Z n*(p:ℚ)^(k+4)*R k N n := by
    have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [pow_add ((p:ℚ)) (k+4)]
    field_simp
  rw [← heq] at he
  refine ⟨?_,he⟩
  simpa only [mul_div_cancel_left₀ _ hv.ne] using he.left.div hv.refl hv

end OddZeta.SingleRow

#lint+ docBlameThm

