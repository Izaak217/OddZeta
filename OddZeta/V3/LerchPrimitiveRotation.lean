module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveDetect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact order and admissible support of the real radical rotation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {N M Q e : ℕ} [NeZero N] [NeZero e] [NeZero Q] {I : Type} [Fintype I]

/-- Translation by twice the ordinary phase block is the primitive
rotation. This holds even when the reduced denominator is even. -/
theorem weight_shift (hQ : Q = N * M) (i : Index) (hl : i.level = N) (b : ZMod Q) :
    weight N i (b + ((2 * M : ℕ) : ZMod Q)) = i.frequency⁻¹ * weight N i b := by
  subst N
  have hp : stdAddChar (b + ((2 * M : ℕ) : ZMod Q)) =
      stdAddChar b * stdAddChar (2 : ZMod i.level) := by
    rw [two_mul, Nat.cast_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      rotation_generator hQ, ← AddChar.map_add_eq_mul, one_add_one_eq_two]
  rw [weight, weight, label, label, hp, mul_pow, phase_pow_period, mul_one, mul_pow,
    mul_inv_rev, Index.frequency, mul_left_comm]

/-- The eigencharacter for any chosen frequency is faithful on the
period of twice the shift. -/
theorem character (i : Index) (he : i.period = e) :
    ∃ χ : AddChar (ZMod e) ℂ, Function.Injective χ ∧ χ 1 = i.frequency := by
  have hp : IsPrimitiveRoot i.frequency e := by
    rw [← he, ← i.frequency_order]
    exact IsPrimitiveRoot.orderOf _
  refine ⟨AddChar.zmodChar e hp.pow_eq_one, ?_, ?_⟩
  · intro a b hab
    exact ZMod.val_injective e (hp.pow_inj a.val_lt b.val_lt hab)
  · simpa only [Nat.cast_one, pow_one] using AddChar.zmodChar_apply' hp.pow_eq_one 1

/-- A finite array in one frequency is an eigenarray, regardless of
which of the two possible shifts its individual terms use. -/
theorem total_shift (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hl : ∀ i, (x i).level = N) (u : I) (hs : ∀ i, (x i).frequency = (x u).frequency)
    (b : ZMod Q) : total N x c (b + ((2 * M : ℕ) : ZMod Q)) =
      (x u).frequency⁻¹ * total N x c b := by
  rw [total, total, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [weight_shift hQ _ (hl i), hs, mul_left_comm]

/-- At every even conductor the opposite phase reverses the coefficient. -/
theorem packet_opposite (i : Index) (hm : Even i.f) (z : ℂ) (hz : z ^ i.f = 1) :
    packet i (-z) = -packet i z := by
  obtain ⟨j, hj, _⟩ := phase_unique hz
  obtain ⟨j', hj', _⟩ := phase_unique (show (-z) ^ i.f = 1 by rw [hm.neg_pow, hz])
  rw [← hj', packet_phase i rfl, ← hj, packet_phase i rfl]
  exact Boundary.opposite _ hm (hj'.trans (congrArg Neg.neg hj.symm))

/-- A nonzero packet cannot have conductor twice an odd integer. The two
opposite phases would have different orders. -/
theorem packet_admissible (i : Index) (z : ℂ) (hz : packet i z ≠ 0) :
    Odd i.f ∨ 4 ∣ i.f := by
  have ho : orderOf z = i.f := by_contra fun h => hz (packet_support i z h)
  have hp : z ^ i.f = 1 := by rw [← ho, pow_orderOf_eq_one]
  rcases Nat.even_or_odd i.f with hm | hm
  · right
    obtain ⟨a, ha⟩ := hm.two_dvd
    rcases Nat.even_or_odd a with he | he
    · obtain ⟨b, hb⟩ := he
      exact ⟨b, by omega⟩
    have hpos := NeZero.pos i.f
    have hne : z ^ a ≠ 1 := fun h => (Nat.not_dvd_of_pos_of_lt
      (show 0 < a by omega) (show a < i.f by omega)) (ho ▸ orderOf_dvd_of_pow_eq_one h)
    have hs : z ^ a = -1 := (sq_eq_one_iff.mp (show (z ^ a) ^ 2 = 1 by
      rw [← pow_mul, mul_comm, ← ha, hp])).resolve_left hne
    have hneg : (-z) ^ a = 1 := by rw [he.neg_pow, hs, neg_neg]
    have hno : orderOf (-z) ≠ i.f := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt (show 0 < a by omega) (show a < i.f by omega))
        (h ▸ orderOf_dvd_of_pow_eq_one hneg)
    exact (hz (neg_eq_zero.mp ((packet_opposite i hm z hp).symm.trans
      (packet_support i _ hno)))).elim
  · exact Or.inl hm

/-- Every supported order in the primitive relation is admissible. -/
theorem admissible (N : ℕ) (x : I → Index) (c : I → ℂ) {m : ℕ}
    (hm : m ∈ orders N (total N x c : ZMod Q → ℂ)) : Odd m ∨ 4 ∣ m := by
  obtain ⟨b, hb, rfl⟩ := mem_orders.mp hm
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hb
  have hn : packet (x i) (label N b) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hi)
  have ho : labelOrder N b = (x i).f := by_contra fun h => hn (packet_support _ _ h)
  rw [ho]
  exact packet_admissible _ _ hn


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
