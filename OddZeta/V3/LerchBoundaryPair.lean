module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryAdic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # At least two distinct readable signs over each primitive frequency · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Boundary

open Finset
open scoped Classical

open ZMod Ordinary Primitive Damping


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {q : Nat.Primes} {ℓ m n Q : ℕ} [NeZero m] [NeZero Q] {j : ZMod m} {b : ZMod Q}

/-- A primitive rational prime strictly exceeds the conductor. -/
theorem above (H : Divisor q m n) (hℓ : ℓ ∈ n.primeFactors) : m < ℓ := by
  have hp := Nat.prime_of_mem_primeFactors hℓ
  have : Fact ℓ.Prime := ⟨hp⟩
  have ho := H.order ℓ hℓ
  have hn : (q.val : ZMod ℓ) ≠ 0 := by
    intro hz
    have hs : (q.val : ZMod ℓ) ^ m = 1 := by rw [← ho,pow_orderOf_eq_one]
    rw [hz,zero_pow (NeZero.ne m)] at hs
    exact zero_ne_one hs
  have hd := orderOf_dvd_card_sub_one hn
  rw [ho] at hd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  have hpos := hp.one_lt
  omega

/-- The readable signs may lie over the opposite square phase at even conductors. -/
def Readable (D : Places V P) (q : Nat.Primes) (j : ZMod m) (z : ℂ) : Prop :=
  z ≠ 0 ∧ Related (stdAddChar j) (z ^ 2) ∧ Nonempty (Reading D q m z)

/-- Specialization of the full rotation selection to period one. -/
theorem readable (F : FiniteReadings D.v) (hℓ : m < ℓ) (hj : IsUnit j)
    (hr : Related (stdAddChar j) (label (2 * 1) b)) (ha : AtSign D.v q 1 m ℓ b) :
    Readable D q j (label 1 b) := by
  obtain ⟨A,-,hq,-,hc,-⟩ := ha
  have ho : labelOrder (2 * 1) b = m := hr.1.trans (order_phase j hj)
  rw [Nat.mul_one,pow_one] at hc
  refine ⟨pow_ne_zero _ (Damping.phase_nonzero b),by rw [Primitive.square]; exact hr,?_⟩
  exact reading F A hℓ hq (sign_order ho) hc

/-- Two distinct signs are readable for every unit frequency. The conclusion
does not prescribe how the pair is distributed over the two square phases. -/
theorem readable_pair (F : FiniteReadings D.v) (q : Nat.Primes) (hm : 3 ≤ m)
    (ha : Odd m ∨ 4 ∣ m) (hj : IsUnit j) :
    ∃ z w : ℂ, z ≠ w ∧ Readable D q j z ∧ Readable D q j w := by
  by_contra hn
  have both (s : ZMod 2) : Readable D q j (phaseRoot j s) := by
    have he : phaseRoot j s ^ (2*m) = 1 := by rw [pow_mul,phaseRoot_pow,phase_pow_period]
    obtain ⟨b,hb,-⟩ := phase_unique he
    have hv : label (2 * 1) b = stdAddChar j := by
      rw [label,Nat.mul_one,hb,phaseRoot_pow]
    have ho : labelOrder (2 * 1) b = m := by rw [labelOrder,hv,order_phase j hj]
    obtain ⟨n,H,-,h⟩ := factor_places F q hm ha ho
    obtain ⟨ℓ,hp,hd⟩ := Nat.exists_prime_and_dvd H.nontrivial.ne'
    have hℓ := Nat.mem_primeFactors.mpr ⟨hp,hd,(lt_trans zero_lt_one H.nontrivial).ne'⟩
    have ht := above H hℓ
    rcases h ℓ hℓ with h|⟨a,d,hne,ha,hd,hA,hD⟩
    · have hr := readable F ht hj ⟨congrArg orderOf hv,Or.inl hv⟩ h
      rw [label,pow_one,hb] at hr
      exact hr
    · rw [hv] at ha hd
      exact (hn ⟨_,_,hne,readable F ht hj ha hA,readable F ht hj hd hD⟩).elim
  exact hn ⟨_,_,phase_ne j,both 0,both 1⟩

end OddZeta.V3.Lerch.Boundary
end

#lint+ docBlameThm
