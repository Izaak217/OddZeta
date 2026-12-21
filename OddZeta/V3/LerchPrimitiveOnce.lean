module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveCyclo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing every prime shared with the conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m d ℓ y x A : ℕ} {q : Nat.Primes}

/-- If a prime divides an order-m cyclotomic value and m, it already
occurs at the smaller geometric difference for m divided by that prime. -/
theorem early_prime (hp : ℓ.Prime) (hx : 1 < x) (hd : ℓ ∣ x ^ ℓ - 1) :
    ℓ ∣ x - 1 := by
  have : Fact ℓ.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  rwa [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_pow,ZMod.pow_card,
    ← Nat.cast_sub hx.le] at hd

/-- For an odd prime the geometric quotient at the next prime step
is divisible by that prime at most once. -/
theorem no_square_odd (hp : ℓ.Prime) (ho : Odd ℓ) (hx : 1 < x)
    (hd : (x - 1) * ℓ ^ 2 ∣ x ^ ℓ - 1) : False := by
  have : Fact ℓ.Prime := ⟨hp⟩
  have h₁ := Nat.sub_pos_of_lt hx
  have h₂ := Nat.sub_pos_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have he := early_prime hp hx ((dvd_mul_of_dvd_right
    (dvd_pow_self ℓ (by decide : 2 ≠ 0)) (x - 1)).trans hd)
  have hne : ¬ℓ ∣ x := by
    intro h
    have ht := Nat.dvd_sub h he
    rw [Nat.sub_sub_self hx.le] at ht
    exact hp.ne_one (Nat.eq_one_of_dvd_one ht)
  have ht := Nat.multiplicity_pow_sub_pow ho hx he hne hp.ne_zero
  rw [one_pow, Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp, hp.factorization_self] at ht
  have h := (Nat.factorization_le_iff_dvd (mul_ne_zero h₁.ne' (pow_ne_zero _ hp.ne_zero))
    h₂.ne').mpr hd ℓ
  rw [Nat.factorization_mul h₁.ne' (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_self, ht] at h
  omega

/-- At the prime two, the earlier base is already a square. -/
theorem no_square_two (hx : 1 < x) (he : x = y ^ 2)
    (hd : (x - 1) * 2 ^ 2 ∣ x ^ 2 - 1) : False := by
  have h₀ : x ^ 2 - 1 = (x - 1) * (x + 1) := by
    simpa only [one_pow, mul_comm] using Nat.pow_two_sub_pow_two x 1
  rw [h₀] at hd
  have h4 : 4 ∣ x + 1 := Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt hx) hd
  have h : ∀ z : ZMod 4, z ^ 2 + 1 ≠ 0 := by decide
  rw [he, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h4
  exact h _ h4

/-- Any shared prime is removed entirely by a single gcd with m. -/
theorem cyclo_no_square (hm : 0 < m) (ha : Odd m ∨ 4 ∣ m)
    (hp : ℓ.Prime) (hd : ℓ ∣ m) : ¬ℓ ^ 2 ∣ cyclo q m := by
  intro h
  let d := m / ℓ
  have he : d * ℓ = m := Nat.div_mul_cancel hd
  have hd₀ : d ≠ 0 := fun h => hm.ne' (by rw [← he,h,zero_mul])
  have hx := one_lt_pow₀ q.property.one_lt hd₀
  have hlt : d < m := by rw [← he]; exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hd₀) hp.one_lt
  have hd' : d ∣ m := ⟨ℓ, he.symm⟩
  have hh := (Nat.mul_dvd_mul_left (q.val ^ d - 1) h).trans (earlier_dvd q hd' hlt)
  have hh' : (q.val ^ d - 1) * ℓ ^ 2 ∣ (q.val ^ d) ^ ℓ - 1 := by rwa [← pow_mul, he]
  rcases hp.eq_two_or_odd with rfl | ho
  · have h₂ : 2 ∣ d := by rw [Nat.odd_iff] at ha; omega
    exact no_square_two hx (y := q.val ^ (d / 2)) (by rw [← pow_mul,Nat.div_mul_cancel h₂]) hh'
  · exact no_square_odd hp (Nat.odd_iff.mpr ho) hx hh'

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
