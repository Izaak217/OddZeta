module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTable
public import OddZeta.V3.LerchPrimitiveTotient
public import OddZeta.V3.LerchPrimitiveMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction of full primitive factors to the complete short list · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {p m n : ℕ} {q : Nat.Primes}

/-- The exponential defeats the cubic term from totient 19 onward. -/
theorem exp_cubic (u : ℕ) (hu : 19 ≤ u) : 225 * u ^ 3 ≤ 4 * 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h : (u + 1) ^ 3 ≤ 2 * u ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (u ^ 2) hu, Nat.mul_le_mul_right u hu]
    rw [pow_succ 2 u]
    nlinarith

/-- The elementary preliminary estimate is enough to leave only the
finite range for the entire family of full orbits. -/
theorem full_trial (hp : p.Prime) (hm : 3 ≤ m) (ha : Odd m ∨ 4 ∣ m)
    (h : p ^ m.totient < 25 * m ^ 2) : TrialTest p m := by
  have h₂ := (Nat.pow_le_pow_left hp.two_le m.totient).trans_lt h
  have ht := totient_admissible ha
  have hu : m.totient ≤ 18 := by
    by_contra! hgt
    nlinarith [exp_cubic _ hgt]
  have hm' : m < 115 := by nlinarith [Nat.pow_le_pow_left hu 3]
  have hr : m % 4 ≠ 2 := by
    rcases ha with ⟨b, hb⟩ | ⟨b, hb⟩ <;> omega
  obtain ⟨h₁, hsmall⟩ := trial_table ⟨m, hm'⟩ hm hr h₂
  have hp' : p < 20 := by
    by_contra! hge
    exact (not_le_of_gt h) (h₁.trans (Nat.pow_le_pow_left hge _))
  exact hsmall ⟨p, hp'⟩ hp h

/-- Every nontrivial factor of a primitive divisor exceeds the order. -/
theorem Divisor.factor_large (H : Divisor q m n) (hm : 0 < m)
    {k : ℕ} (hk : 1 < k) (hd : k ∣ n) : m < k := by
  refine Divisor.large (q := q) ⟨hk, hd.trans H.divides, ?_⟩ hm
  exact fun ℓ hℓ => H.order ℓ (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hℓ).1,
    (Nat.mem_primeFactors.mp hℓ).2.1.trans hd, (lt_trans zero_lt_one H.nontrivial).ne'⟩)

/-- Data at an unsplit orbit. The lower estimate and saturation are both
purely facts about divisibility of the rational integer p^m minus one. -/
def FullFactor (q : Nat.Primes) (m n : ℕ) : Prop :=
  q.val ^ m.totient < 4 * n * m ∧ ∀ k, Witness q.val m k → k ∣ n

/-- Necessity of one of the displayed integer pairs at every short full
orbit. The proof allows powers of a primitive prime. -/
theorem full_list (hm : 3 ≤ m) (ha : Odd m ∨ 4 ∣ m) (H : Divisor q m n)
    (hF : FullFactor q m n) (hs : Short q.val m n) : FullList q.val m n := by
  have h : q.val ^ m.totient < 25 * m ^ 2 :=
    hF.1.trans (by nlinarith [Nat.mul_lt_mul_of_pos_right hs.1 (show 0 < m by omega)])
  obtain ⟨hw, ht⟩ := full_trial q.property hm ha h
  have hd := hF.2 _ hw
  have hn := Nat.le_of_dvd (lt_trans zero_lt_one H.nontrivial) hd
  obtain ⟨hl, hcut⟩ := ht ⟨by have := hs.1; omega, fun hp => by have := hs.2 hp; omega⟩
  suffices he : n = trial q.val m by rw [he]; exact hl
  obtain ⟨k, hk⟩ := hd
  by_cases hone : k = 1
  · rw [hk, hone, mul_one]
  have hpos : 0 < k := Nat.pos_of_ne_zero fun hz => by
    have h1 := H.nontrivial
    rw [hk, hz, mul_zero] at h1
    omega
  have hu := H.factor_large (by omega) (show 1 < k by omega) (show k ∣ n by rw [hk]; exact dvd_mul_left _ _)
  have hc := Nat.mul_le_mul_right (trial q.val m) (show m + 1 ≤ k by omega)
  have hf := hs.1
  nlinarith


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
