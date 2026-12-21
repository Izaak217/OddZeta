module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveOnce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive divisors obtained by removing the conductor gcd · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m n q A ℓ : ℕ} {p : Nat.Primes}

/-- Remove the exact contribution shared with the conductor. -/
def strip (m A : ℕ) : ℕ := A / A.gcd m

/-- The removed factor accounts exactly for the discrepancy. -/
theorem strip_mul (m A : ℕ) : strip m A * A.gcd m = A :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

/-- The remaining integer divides the original one. -/
theorem strip_dvd (m A : ℕ) : strip m A ∣ A :=
  ⟨_, (strip_mul m A).symm⟩

/-- A lower bound on the retained part, valid even when only one
sign orbit of the full cyclotomic product is selected. -/
theorem strip_bound (hm : 0 < m) (A : ℕ) : A ≤ strip m A * m := by
  calc
    _ = strip m A * A.gcd m := (strip_mul m A).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _))

/-- Every remaining prime has exact order m, even for an arbitrary
integer factor of the full cyclotomic value. -/
theorem strip_order (hm : 0 < m) (ha : Odd m ∨ 4 ∣ m) (hA : A ∣ cyclo p m)
    (hp : ℓ.Prime) (hd : ℓ ∣ strip m A) : orderOf (p.val : ZMod ℓ) = m := by
  have hd' := hd.trans (strip_dvd m A)
  apply cyclo_order hp (hd'.trans hA)
  intro h
  have hℓ := Nat.dvd_gcd hd' h
  have hsq : ℓ ^ 2 ∣ A := by
    rw [sq]
    exact (Nat.mul_dvd_mul hd hℓ).trans (dvd_of_eq (strip_mul m A))
  exact cyclo_no_square hm ha hp h (hsq.trans hA)

/-- All input conditions of the divisor obstruction other than its
size are automatic after this deletion. -/
theorem strip_divisor (hm : 0 < m) (ha : Odd m ∨ 4 ∣ m) (hA : A ∣ cyclo p m)
    (h : 1 < strip m A) : Divisor p m (strip m A) := by
  refine ⟨h,(strip_dvd m A).trans (hA.trans (cyclo_dvd p hm)),fun ℓ hℓ => ?_⟩
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hℓ
  exact strip_order hm ha hA hp hd

/-- A witness to a genuinely new prime-power factor of p^m minus one
divides the order-m cyclotomic value. -/
theorem witness_cyclo (hm : 0 < m) (h : Witness p.val m n) : n ∣ cyclo p m := by
  have hd := h.2.1
  rw [← cyclo_prod p hm, ← Nat.cons_self_properDivisors hm.ne', prod_cons] at hd
  have hc : n.Coprime (∏ d ∈ m.properDivisors, cyclo p d) := by
    rw [Nat.coprime_prod_right_iff]
    intro d h'
    exact (h.2.2 ⟨d,(Nat.mem_properDivisors.mp h').2⟩
      (Nat.pos_of_mem_properDivisors h')).of_dvd_right (cyclo_dvd p (Nat.pos_of_mem_properDivisors h'))
  exact hc.dvd_of_dvd_mul_right hd

/-- A witness cannot share a prime divisor with the conductor. -/
theorem witness_coprime (hm : 0 < m) (h : Witness p.val m n) : n.Coprime m := by
  by_contra h'
  obtain ⟨ℓ,hp,hn,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h'
  obtain ⟨d,hmd⟩ := hd
  have he : d * ℓ = m := (Nat.mul_comm _ _).trans hmd.symm
  have hpos : 0 < d := Nat.pos_of_ne_zero fun h => hm.ne' (by rw [← he,h,zero_mul])
  have hlt : d < m := by rw [← he]; exact lt_mul_of_one_lt_right hpos hp.one_lt
  have hx := one_lt_pow₀ p.property.one_lt hpos.ne'
  have hℓ := hn.trans h.2.1
  have hp' := early_prime hp hx (by rwa [← pow_mul, he])
  have hc := h.2.2 ⟨d,hlt⟩ hpos
  have h1 := Nat.dvd_gcd hn hp'
  rw [hc.gcd_eq_one] at h1
  exact hp.ne_one (Nat.eq_one_of_dvd_one h1)

/-- The unrestricted cyclotomic deletion retains every primitive witness
with its full exponent. -/
theorem strip_saturated (hm : 0 < m) (h : Witness p.val m n) : n ∣ strip m (cyclo p m) := by
  have hc := (witness_coprime hm h).of_dvd_right (Nat.gcd_dvd_right (cyclo p m) m)
  exact hc.dvd_of_dvd_mul_right (by rw [strip_mul]; exact witness_cyclo hm h)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
