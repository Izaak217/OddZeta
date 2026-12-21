module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction at a prime without choosing a residue field · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

variable {p m : ℕ} {x y : ℂ}

namespace Adic

variable (D : Adic p)

/-- Reduction to the identity in the residue field, including equality. -/
def Close (x : ℂ) : Prop := x = 1 ∨ 0 < D.v (1 - x)

/-- The complementary factor of a unit has nonnegative valuation away from zero. -/
theorem complement_nonnegative (hx : x ≠ 0) (hu : D.v x = 0) (h : x ≠ 1) :
    0 ≤ D.v (1 - x) := by
  simpa only [D.one, hu, min_self] using D.sub one_ne_zero hx h.symm

/-- A nonzero pairing with a unit complement implies reduction to one. -/
theorem close_of_nonzero (hx : x ≠ 0) (hu : D.v x = 0) (h : D.v (1 - x) ≠ 0) :
    D.Close x := by
  by_cases h1 : x = 1
  · exact Or.inl h1
  · exact Or.inr ((D.complement_nonnegative hx hu h1).lt_of_ne h.symm)

/-- Products of units reducing to one reduce to one. -/
theorem close_mul (hx : x ≠ 0) (hu : D.v x = 0)
    (hx' : D.Close x) (hy' : D.Close y) : D.Close (x * y) := by
  by_cases h1 : x = 1
  · rwa [h1, one_mul]
  by_cases h2 : y = 1
  · rwa [h2, mul_one]
  by_cases h3 : x * y = 1
  · exact Or.inl h3
  exact Or.inr ((lt_min (hx'.resolve_left h1) (hy'.resolve_left h2)).trans_le
    (D.triangle hx hu h1 h2 h3).2.1)

/-- All nonnegative powers preserve reduction to the identity. -/
theorem close_pow (hx : x ≠ 0) (hu : D.v x = 0) (h : D.Close x) (n : ℕ) :
    D.Close (x ^ n) := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih => rw [pow_succ']; exact D.close_mul hx hu h ih

/-- The valuation of the inverse of a nonzero element. -/
theorem inv (hx : x ≠ 0) : D.v x⁻¹ = -D.v x := by
  have he := D.mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, D.one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

/-- Inversion of units preserves reduction to one. -/
theorem close_inv (hx : x ≠ 0) (hu : D.v x = 0) (h : D.Close x) : D.Close x⁻¹ := by
  by_cases h1 : x = 1
  · exact Or.inl (by rw [h1, inv_one])
  have he : 1 - x⁻¹ = -(x⁻¹ * (1 - x)) := by rw [mul_sub, mul_one, inv_mul_cancel₀ hx, neg_sub]
  right
  rw [he, D.neg, D.mul (inv_ne_zero hx) (sub_ne_zero.mpr (Ne.symm h1)),
    D.inv hx, hu, neg_zero, zero_add]
  exact h.resolve_left h1

/-- Reduction is injective on the roots of order prime to p. The derivative
identity forces every nonidentity difference at this level to have value zero. -/
theorem close_root (hm : 0 < m) (hp : ¬p ∣ m) (hx : x ^ m = 1) (h : D.Close x) : x = 1 := by
  by_contra h1
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j, rfl, _⟩ := phase_unique hx
  have hj : j ≠ 0 := fun hj => h1 (by rw [hj, AddChar.map_zero_eq_one])
  have he := D.derivative_sum m
  rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at he
  have hl : D.v (1 - ZMod.stdAddChar j) ≤
      ∑ i ∈ univ.erase (0 : ZMod m), D.v (1 - ZMod.stdAddChar i) :=
    single_le_sum (f := fun i => D.v (1 - ZMod.stdAddChar i))
      (fun i hi => D.complement_nonnegative (phase_nonzero i)
        (D.root hm (phase_pow_period i)) (phase_ne_one (mem_erase.mp hi).1))
      (mem_erase.mpr ⟨hj, mem_univ j⟩)
  exact (h.resolve_left h1).not_ge (hl.trans he.le)

/-- If a unit t times a root of order m prime to p reduces to one, then
every exponent at which t reduces to one is divisible by m. -/
theorem order_divides {t : ℂ} (ht : t ≠ 0) (hu : D.v t = 0)
    (hm : 0 < m) (hp : ¬p ∣ m) (hx : orderOf x = m) (h : D.Close (t * x))
    {n : ℕ} (hn : D.Close (t ^ n)) : m ∣ n := by
  have hxm : x ^ m = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hxm
    exact zero_ne_one hxm
  have htn := pow_ne_zero n ht
  have hun : D.v (t ^ n) = 0 := by rw [D.pow ht, hu, mul_zero]
  have hk := D.close_pow (mul_ne_zero ht hx0)
    (by rw [D.mul ht hx0, hu, D.root hm hxm, zero_add]) h n
  have hr := D.close_mul (inv_ne_zero htn) (by rw [D.inv htn, hun, neg_zero])
    (D.close_inv htn hun hn) hk
  rw [mul_pow, inv_mul_cancel_left₀ htn] at hr
  rw [← hx]
  exact orderOf_dvd_of_pow_eq_one (D.close_root hm hp (by rw [← pow_mul, mul_comm n,
    pow_mul, hxm, one_pow]) hr)

end Adic


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
