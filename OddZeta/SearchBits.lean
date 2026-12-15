module

import Batteries.Tactic.Lint
public import OddZeta.SearchCutTiles
public import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchBits · v0.3.1

Aggregate binary widths of the remainder lists and of the exact Chinese remainder lift.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Aggregate bit width of the canonical residues modulo the prescribed
prime powers. A residue of modulus one requires no bits. -/
def slots (S : Finset ℕ) (k : ℕ) : ℕ := ∑ p ∈ S, E (p^k)

/-- A canonical residue fits its unsigned slot. -/
theorem fits_slot {p : ℕ} (hp : p.Prime) (k : ℕ) (v : ℤ) :
    0 ≤ v % (p:ℤ)^k ∧ v % (p:ℤ)^k < (2:ℤ)^E (p^k) := by
  have h : 0 < (p:ℤ)^k := by exact_mod_cast pow_pos hp.pos k
  exact ⟨Int.emod_nonneg _ h.ne',(Int.emod_lt_of_pos _ h).trans_le
    (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (p^k))⟩

variable {X : ℕ} {z : ℕ × ℕ}

/-- All prime products for the two lifts have at most 16 X bits in
the sense of a ceiling logarithm. -/
theorem prime_budget (hz : z ∈ retained X) :
    modulus (cut X z).primes ≤ 2^(16*X) := by
  have h : (cut X z).primes ⊆ Nat.primesLE (8*X) :=
    fun p hp => Nat.mem_primesLE.mpr ⟨(cut_prime_bound hz hp).le,(cut X z).prime p hp⟩
  have hd : modulus (cut X z).primes ∣ primorial (8*X) := modulus_dvd h
  refine (Nat.le_of_dvd (primorial_pos _) hd).trans ((primorial_le_four_pow _).trans_eq ?_)
  rw [show 4 = (2:ℕ)^2 by decide, ← pow_mul, show 2*(8*X) = 16*X by ring]

/-- The number of slot headers is linearly bounded as well. -/
theorem prime_count (hz : z ∈ retained X) : (cut X z).primes.card ≤ 8*X := by
  have h : (cut X z).primes ⊆ range (8*X) := fun _ hp => mem_range.mpr (cut_prime_bound hz hp)
  exact (card_le_card h).trans_eq (card_range _)

/-- Linear total bit width for a single remainder tree at fixed exponent. -/
theorem slots_bound (hz : z ∈ retained X) (k : ℕ) :
    slots (cut X z).primes k ≤ 16*X*k + 8*X := by
  let S := (cut X z).primes
  have h₁ : (∑ p ∈ S, Nat.log 2 (p^k)) ≤ 16*X*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← prod_pow_eq_pow_sum, pow_mul]
    have h : (∏ p ∈ S, 2^(Nat.log 2 (p^k))) ≤ ∏ p ∈ S, p^k :=
      prod_le_prod (fun p hp => Nat.pow_log_le_self _
        (pow_ne_zero k ((cut X z).prime p hp).ne_zero))
    rw [prod_pow S k (fun p => p)] at h
    exact h.trans (Nat.pow_le_pow_left (prime_budget hz) _)
  have h₂ : slots S k ≤ ∑ p ∈ S, (Nat.log 2 (p^k)+1) := by
    apply sum_le_sum
    intro p _
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_pow_succ_log_self (by decide) (p^k)).le
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h₂
  exact h₂.trans (Nat.add_le_add h₁ (prime_count hz))

/-- The three corner rationals use six lists of exponent eleven. The
clearing factor and the first recovered integer use two more lists of
exponent two. This measures residue payloads, without headers or trees. -/
theorem payload (hz : z ∈ retained X) :
    6*slots (cut X z).primes 11 + 2*slots (cut X z).primes 2 ≤ 1184*X := by
  have h₁ := slots_bound hz 11
  have h₂ := slots_bound hz 2
  omega

/-- The unreduced explicit CRT sum is nonnegative and at most one full
modulus per input entry. -/
theorem lift_bounds {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (a : ℕ → ℤ) :
    0 ≤ lift S a ∧ lift S a ≤ (S.card:ℤ)*modulus S := by
  have ht : ∀ p ∈ S, 0 ≤ liftTerm S a p ∧ liftTerm S a p ≤ (modulus S:ℤ) := by
    intro p h
    have hpos : 0 < (p:ℤ) := by exact_mod_cast (hp p h).pos
    have he : (p:ℤ) * modulus (S.erase p) = modulus S := by
      exact_mod_cast mul_prod_erase S (fun t => t) h
    unfold liftTerm solve
    constructor
    · exact mul_nonneg (Int.emod_nonneg _ hpos.ne') (by positivity)
    · exact (mul_le_mul_of_nonneg_right (Int.emod_lt_of_pos _ hpos).le (by positivity)).trans_eq he
  refine ⟨sum_nonneg (fun p h => (ht p h).1),?_⟩
  exact (sum_le_sum (fun p h => (ht p h).2)).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- Both raw lifts have a linear-size binary bound for every tile,
even when the data include arbitrary bad residues. -/
theorem lift_budget (hz : z ∈ retained X) (a : ℕ → ℤ) :
    0 ≤ lift (cut X z).primes a ∧ lift (cut X z).primes a ≤ (2:ℤ)^(24*X) := by
  have h := lift_bounds (cut X z).prime a
  have h₁ := (prime_count hz).trans (show 8*X < 2^(8*X) from Nat.lt_two_pow_self).le
  have h₂ := Nat.mul_le_mul h₁ (prime_budget hz)
  rw [← pow_add, show 8*X+16*X = 24*X by ring] at h₂
  exact ⟨h.1,h.2.trans (by exact_mod_cast h₂)⟩

end OddZeta.Search

#lint+ docBlameThm
