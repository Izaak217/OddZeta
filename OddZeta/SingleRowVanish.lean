module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCarry
/-! # OddZeta.SingleRowVanish · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p k n N m ℓ a b : ℕ} [hp : Fact p.Prime]

/-- A p-integral rational is a unit or is congruent to zero. -/
theorem good_or_vanish {x : ℚ} (h : Agree p x x) : Good p x ∨ Agree p x 0 := by
  obtain ⟨r,hr,_⟩ := h
  rcases eq_or_ne r 0 with rfl | hr'
  · exact Or.inr ⟨_,hr,Red.zero⟩
  · exact Or.inl ⟨_,hr,hr'⟩

/-- Multiplication by a p-unit preserves and reflects vanishing. -/
theorem vanish_mul_iff {x y : ℚ} (hx : Good p x) :
    Agree p (x*y) 0 ↔ Agree p y 0 := by
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ hx.ne,zero_div] using h.div hx.refl hx
  · intro h
    simpa only [mul_zero] using hx.refl.mul h

/-- Vanishing of an integer reduces to its ordinary residue in ZMod. -/
theorem vanish_int_iff (z : ℤ) : Agree p (z:ℚ) 0 ↔ (z:ZMod p) = 0 := by
  constructor
  · rintro ⟨r,hr,hz⟩
    exact ((Red.int z).unique hr).trans (hz.unique Red.zero)
  · intro h
    exact ⟨_,Red.int z,by rw [h]; exact Red.zero⟩

/-- With the shorter coefficient a unit, the equation detecting all
missing digits is exactly the same congruence at every Taylor order. -/
theorem carry_zero_iff (hk : k+2 < p) (hb : b < p) (ha : a < p)
    (hn : n=p*m+b) (hN : N=p*ℓ+a) (hc : p ≤ a+b)
    (hs : 2*n < p*p) (hx : N+n < p*p) (hg : Good p (seed k ℓ (m+1))) :
    Agree p ((p:ℚ)^(k+4+n.centralBinom.factorization p)*R k N n) 0 ↔
      (carrySum p b a:ZMod p)=0 := by
  have hl : ℓ+m+1 < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  have h := (carry_residue hk hb ha hn hN hc hs hx).2
  rw [← div_mul_eq_mul_div] at h
  rw [← vanish_mul_iff (carry_unit hk hs),← vanish_int_iff,
    ← vanish_mul_iff (y:=(carrySum p b a:ℚ)) (hg.div ((digit_good hl).pow 4))]
  exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

/-- A nonzero carry residue forces the exact raw order. -/
theorem carry_good (hk : k+2 < p) (hb : b < p) (ha : a < p)
    (hn : n=p*m+b) (hN : N=p*ℓ+a) (hc : p ≤ a+b)
    (hs : 2*n < p*p) (hx : N+n < p*p) (hg : Good p (seed k ℓ (m+1)))
    (hz : (carrySum p b a:ZMod p) ≠ 0) :
    Good p ((p:ℚ)^(k+4+n.centralBinom.factorization p)*R k N n) := by
  exact (good_or_vanish (carry_residue hk hb ha hn hN hc hs hx).1).resolve_right
    (fun h => hz ((carry_zero_iff hk hb ha hn hN hc hs hx hg).mp h))

end OddZeta.SingleRow

#lint+ docBlameThm

