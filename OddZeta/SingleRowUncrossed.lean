module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRetained
public import OddZeta.SingleRowCarry
/-! # OddZeta.SingleRowUncrossed · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- No multiple of the modulus occurs in the closed interval. -/
def Avoid (p u v : ℕ) : Prop := ∀ z : ℕ, u ≤ z → z ≤ v → ¬p ∣ z

/-- The four closed intervals in the two-carry identity, with B=A+1. -/
structure Uncrossed (p A n h e : ℕ) : Prop where
  /-- The order interval. -/
  first : Avoid p n (n+h)
  /-- The doubled interval controlling the central binomial. -/
  twice : Avoid p (2*n) (2*(n+h))
  /-- Every start, including all delayed starts. -/
  left : Avoid p (A*n) (A*(n+h)+e)
  /-- Every right endpoint, including the delays. -/
  right : Avoid p ((A+1)*n) ((A+1)*(n+h)+e)

/-- Location of one native start step or order step inside the ranges. -/
structure NativeInterval (A n h e j y : ℕ) : Prop where
  /-- Lower order bound. -/
  lo : n ≤ j
  /-- Upper order bound. -/
  hi : j ≤ n+h
  /-- Smallest start. -/
  start : A*n ≤ y
  /-- Largest start. -/
  stop : y ≤ A*(n+h)+e

variable {p u v j y n h e A k i t : ℕ}

/-- In an interval with no multiples, quotient is constant and residue
increases from its initial value. -/
theorem Avoid.residue (hh : Avoid p u v) (hp : 0<p) (hl : u≤j) (hu : j≤v) :
    j/p = u/p ∧ u%p ≤ j%p := by
  have h₁ := Nat.div_add_mod u p
  have h₂ := Nat.div_add_mod j p
  have h₃ := Nat.mod_lt u hp
  have he : j/p = u/p := by
    refine le_antisymm ?_ (Nat.div_le_div_right hl)
    by_contra! h
    have h₄ : p*(u/p+1) ≤ p*(j/p) := Nat.mul_le_mul_left p h
    exact hh (p*(u/p+1)) (by rw [Nat.mul_succ]; omega) (by omega) (dvd_mul_right _ _)
  rw [he] at h₂
  exact ⟨he,by omega⟩

/-- A multiple in the doubled interval is necessary for an upward jump
of the central carry. -/
theorem Uncrossed.central_iff (ha : Uncrossed p A n h e) (hp : 0<p)
    (hl : n≤j) (hu : j≤n+h) : p ≤ 2*(j%p) ↔ p ≤ 2*(n%p) := by
  obtain ⟨he,hr⟩ := ha.first.residue hp hl hu
  refine ⟨fun hj => ?_,fun _ => by omega⟩
  by_contra! hn
  have h₁ := Nat.div_add_mod n p
  have h₂ := Nat.div_add_mod j p
  rw [he] at h₂
  have h₃ : p*(2*(n/p)+1) = 2*(p*(n/p))+p := by ring
  exact ha.twice (p*(2*(n/p)+1)) (by omega) (by omega) (dvd_mul_right _ _)

/-- Every native step lies in the two prescribed intervals. -/
theorem native_interval (hi : i<h) (ht : t≤A) (n e : ℕ) :
    NativeInterval A n h e (n+i) (A*(n+i)+e+t) := by
  have h₁ := Nat.mul_le_mul_left A hi
  rw [Nat.mul_succ] at h₁
  constructor <;> first | omega | (rw [Nat.mul_add]; omega) | (rw [Nat.mul_add, Nat.mul_add]; omega)

/-- The carry persists even at a shifted start, with unchanged quotients. -/
theorem Uncrossed.stable (ha : Uncrossed p A n h e) (hp : 0<p)
    (hc : p≤n%p+(A*n)%p) (hj : NativeInterval A n h e j y) :
    j/p = n/p ∧ y/p = A*n/p ∧ p≤j%p+y%p ∧ ¬p ∣ y := by
  obtain ⟨h₁,h₂⟩ := ha.first.residue hp hj.lo hj.hi
  obtain ⟨h₃,h₄⟩ := ha.left.residue hp hj.start hj.stop
  exact ⟨h₁,h₃,by omega,ha.left y hj.start hj.stop⟩

/-- The linear factor of the order step stays invertible at odd primes. -/
theorem Uncrossed.linear [hp : Fact p.Prime] (ha : Uncrossed p A n h e)
    (hp' : 2<p) (hi : i<h) : ¬p ∣ 4*(n+i)+2 := by
  rw [show 4*(n+i)+2 = 2*(2*(n+i)+1) by ring]
  exact hp.out.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) hp')
    (ha.twice _ (by omega) (by omega))

/-- The exact coarse pole interval shared by the transported steps. -/
theorem Uncrossed.shared [hp : Fact p.Prime] (ha : Uncrossed p A n h e)
    (hc : p≤n%p+(A*n)%p) : SharedCut p A n h e (A*n/p) (n/p+1) := by
  intro i hi t ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.stable hp.out.pos hc (native_interval hi ht n e)
  rw [← h₁,← h₂]
  have hm := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp h₄)
  have h₅ := Nat.div_add_mod (n+i) p
  have h₆ := Nat.div_add_mod (A*(n+i)+e+t) p
  have h₇ := Nat.mod_lt (n+i) hp.out.pos
  have h₈ := Nat.mod_lt (A*(n+i)+e+t) hp.out.pos
  constructor <;> first | omega | (simp only [Nat.mul_add p,Nat.mul_one]; omega)

/-- The common shorter band ends strictly below p. -/
theorem Uncrossed.small [Fact p.Prime] (ha : Uncrossed p A n h e)
    (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p) :
    A*n/p+(n/p+1) < p := by
  have h₁ := Nat.mul_le_mul_left A (Nat.le_add_right n h)
  have h₂ := (carried_cut (ha.left _ le_rfl (by omega)) hc).right
  rw [Nat.succ_mul] at hs
  exact Nat.lt_of_mul_lt_mul_left (a:=p) (by omega)

end OddZeta.SingleRow

#lint+ docBlameThm

