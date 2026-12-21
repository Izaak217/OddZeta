module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveAdics
public import OddZeta.V3.LerchPrimitiveOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite place meeting one actual factor of a nonzero orbit product · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {q : Nat.Primes} {n ℓ m : ℕ} {R : AlgNumbers} {a : ℤ}

/-- Any prime occurring in a primitive divisor can be used as an
unramified place in the sign test. -/
theorem Divisor.place (H : Divisor q m n) (hm : 3 ≤ m) (hℓ : ℓ ∈ n.primeFactors) :
    ¬ℓ ∣ q.val ∧ ¬ℓ ∣ 2 * m ∧ Nonempty (Adic ℓ) := by
  have hp := Nat.prime_of_mem_primeFactors hℓ
  have : Fact ℓ.Prime := ⟨hp⟩
  have ho := H.order ℓ hℓ
  have hn : (q.val : ZMod ℓ) ≠ 0 := by
    intro hz
    have hs : (q.val : ZMod ℓ) ^ m = 1 := by rw [← ho,pow_orderOf_eq_one]
    rw [hz,zero_pow (by omega : m ≠ 0)] at hs
    exact zero_ne_one hs
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hd
  have hmℓ := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  refine ⟨fun h ↦ hn ((ZMod.natCast_eq_zero_iff _ _).mpr h), ?_,
    exists_adic hp (hp.odd_of_ne_two (by omega))⟩
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < m) h
    omega

/-- A nonzero integer divisible by the selected prime has positive valuation. -/
theorem positive_integer (A : Adic ℓ) (hn : a.natAbs ≠ 0) (hd : ℓ ∣ a.natAbs) :
    0 < A.v a := by
  have hv : 0 < A.v (a.natAbs : ℂ) := by
    rw [A.natural _ (Nat.pos_of_ne_zero hn)]
    exact_mod_cast A.prime.factorization_pos_of_dvd hn hd
  rcases Int.natAbs_eq a with h | h
  · rw [h,Int.cast_natCast]
    exact hv
  · rw [h,Int.cast_neg,Int.cast_natCast,A.neg]
    exact hv

/-- One factor of a nonzero signed product must have positive valuation. -/
theorem positive_factor {I : Type} (A : Adic ℓ) (s : Finset I) (g : I → AlgNumbers)
    (he : ∏ i ∈ s, g i = a) (hn : a.natAbs ≠ 0) (hd : ℓ ∣ a.natAbs) :
    ∃ i ∈ s, (g i : ℂ) ≠ 0 ∧ 0 < A.v (g i) := by
  let ι := algebraMap AlgNumbers ℂ
  have h := congrArg ι he
  rw [map_prod,map_intCast] at h
  have h₀ : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hn)
  have hg : ∀ i ∈ s, ι (g i) ≠ 0 := prod_ne_zero_iff.mp (h ▸ h₀)
  have hu := positive_integer A hn hd
  rw [← h,A.prod s (fun i ↦ ι (g i)) hg] at hu
  by_contra! hs
  exact hu.not_ge (sum_nonpos fun i hi ↦ hs i hi (hg i hi))

/-- One of two nonzero factors has positive valuation. -/
theorem positive_pair {x y : ℂ} (A : Adic ℓ) (hn : (x * y : ℂ) ≠ 0) (h : 0 < A.v (x * y)) :
    0 < A.v x ∨ 0 < A.v y := by
  rw [A.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
  by_contra! hs
  linarith

/-- A radical above the base is a unit for the selected finite place. -/
theorem sqrt_unit (A : Adic ℓ) (hq : ¬ℓ ∣ q.val) (hr : R ^ 2 = q.val) :
    A.v R = 0 := by
  have he : (R : ℂ) ^ 2 = q.val := by exact_mod_cast hr
  have hn : (R : ℂ) ≠ 0 := fun h ↦ Nat.cast_ne_zero.mpr q.property.ne_zero
    (he.symm.trans (by rw [h]; norm_num))
  have ht := A.pow hn 2
  rw [he,A.natural _ q.property.pos,Nat.factorization_eq_zero_of_not_dvd hq] at ht
  norm_num at ht
  linarith

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
