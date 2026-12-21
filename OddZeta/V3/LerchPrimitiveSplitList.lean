module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFullList
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The split quadratic sign orbit and its unique short factor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset


open ZMod Damping


variable {q : Nat.Primes} {m n : ℕ}

/-- Weak integral consequences of the split sign norm estimate.
The two inequalities replace the real ratio by 3/2 and 2, respectively. -/
def SplitFactor (q : Nat.Primes) (m n : ℕ) : Prop :=
  Odd m ∧ q.val ∣ m ∧ ((q.val = 5 ∧ 15 * 3 ^ m.totient < 4 * n * m * 2 ^ m.totient) ∨
    (13 ≤ q.val ∧ 3 * q.val * 2 ^ m.totient < 4 * n * m))

/-- Growth for split prime 5. -/
theorem split_five_growth (u : ℕ) (hu : 28 ≤ u) :
    144 * u ^ 3 * 2 ^ u ≤ 45 * 3 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h : 2 * (u + 1) ^ 3 ≤ 3 * u ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (u ^ 2) hu, Nat.mul_le_mul_right u hu]
    rw [pow_succ 2, pow_succ 3]
    nlinarith [Nat.mul_le_mul_right (2 ^ u) h]

/-- Growth for every larger split prime. -/
theorem split_large_growth (u : ℕ) (hu : 12 ≤ u) :
    144 * u ^ 3 ≤ 9 * 13 * 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h : (u + 1) ^ 3 ≤ 2 * u ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (u ^ 2) hu, Nat.mul_le_mul_right u hu]
    rw [pow_succ 2 u]
    nlinarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
/-- Only two conductors remain after the elementary growth comparison. -/
theorem split_range (hm : 3 ≤ m) (h : SplitFactor q m n) (hs : Short q.val m n) :
    q.val = 5 ∧ (m = 5 ∨ m = 15) := by
  obtain ⟨ho, hd, ⟨hq, hf⟩ | ⟨hq, hf⟩⟩ := h
  · have hs' := hs.2 (by omega)
    have hl : 45 * 3 ^ m.totient < 64 * m ^ 2 * 2 ^ m.totient := by
      nlinarith [Nat.mul_le_mul_right (2 ^ m.totient)
        (Nat.mul_le_mul_right m hs'.le)]
    have hu : m.totient < 28 := by
      by_contra! hu
      nlinarith [split_five_growth _ hu,
        Nat.mul_le_mul_right (2 ^ m.totient) (totient_admissible (.inl ho))]
    have hm' : m < 211 := by
      nlinarith [Nat.pow_le_pow_left (show m.totient ≤ 27 by omega) 3,
        totient_admissible (.inl ho)]
    rw [hq] at hd
    obtain ⟨b, hb⟩ := hd
    obtain ⟨j, hj⟩ : Odd b := by
      obtain ⟨a, ha⟩ := ho
      exact ⟨b / 2, by omega⟩
    have ht : ∀ r : Fin 21, let a := 5 * (2 * r.val + 1); a.totient < 28 → 45 * 3 ^ a.totient < 64 * a ^ 2 * 2 ^ a.totient →
            a = 5 ∨ a = 15 := by decide +kernel
    have he : m = 5 * (2 * j + 1) := by omega
    rw [he] at hu hl ⊢
    exact ⟨hq, ht ⟨j, by omega⟩ hu hl⟩
  · have hu : 12 ≤ m.totient := by
      have ht := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_prime q.property] at ht
      exact (show 12 ≤ q.val - 1 by omega).trans
        (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) ht)
    have hs' := hs.2 (by omega)
    nlinarith [split_large_growth _ hu, totient_admissible (.inl ho),
      Nat.mul_le_mul_right m hs'.le, Nat.mul_le_mul_right (2 ^ m.totient) hq]

/-- A prime of a primitive factor of a positive order is itself 1 mod m. -/
theorem Divisor.congruence (H : Divisor q m n) (hm : 0 < m)
    {ℓ : ℕ} (hp : ℓ.Prime) (hd : ℓ ∣ n) : m ∣ ℓ - 1 := by
  have hn := lt_trans zero_lt_one H.nontrivial
  have ho := H.order ℓ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
  have : Fact ℓ.Prime := ⟨hp⟩
  have hq : (q.val : ZMod ℓ) ≠ 0 := by
    intro hz
    have hpow : (q.val : ZMod ℓ) ^ m = 1 := by rw [← ho, pow_orderOf_eq_one]
    rw [hz, zero_pow hm.ne'] at hpow
    exact zero_ne_one hpow
  rw [← ho]
  exact ZMod.orderOf_dvd_card_sub_one hq

/-- At conductor 15 the only candidates below 80 are 31 and 61.
The former is already present at 3 and the latter does not divide. -/
theorem no_fifteen (hq : q.val = 5) (H : Divisor q 15 n) (hn : n < 80) : False := by
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd H.nontrivial.ne'
  have hn' := lt_trans zero_lt_one H.nontrivial
  have hl := (Nat.le_of_dvd hn' hd).trans_lt hn
  have hh := H.congruence (by decide) hp hd
  have hdv := hd.trans H.divides
  rw [hq] at hdv
  have ht : ∀ p : Fin 80, p.val.Prime → 15 ∣ p.val - 1 →
      p.val ∣ 5 ^ 15 - 1 → p.val = 31 := by decide +kernel
  have he : ℓ = 31 := ht ⟨ℓ, hl⟩ hp hh hdv
  subst ℓ
  have ho := H.order 31 (Nat.mem_primeFactors.mpr ⟨hp, hd, hn'.ne'⟩)
  rw [hq] at ho
  have h3 : ((5 : ℕ) : ZMod 31) ^ 3 = 1 := by decide +kernel
  have h := orderOf_dvd_of_pow_eq_one h3
  rw [ho] at h
  norm_num at h

/-- At conductor 5 a short factor must consist of one 11. -/
theorem only_eleven (H : Divisor q 5 n) (hn : 3 * n < 16 * 5) : n = 11 := by
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd H.nontrivial.ne'
  have hn' := lt_trans zero_lt_one H.nontrivial
  have hl : ℓ < 27 := (Nat.le_of_dvd hn' hd).trans_lt (by omega)
  have hh := H.congruence (by decide) hp hd
  have ht : ∀ p : Fin 27, p.val.Prime → 5 ∣ p.val - 1 → p.val = 11 := by decide +kernel
  have he : ℓ = 11 := ht ⟨ℓ, hl⟩ hp hh
  subst ℓ
  obtain ⟨k, hk⟩ := hd
  by_cases h : 1 < k
  · have hu := H.factor_large (by decide) h (show k ∣ n by rw [hk]; exact dvd_mul_left _ _)
    omega
  · omega

/-- The only possible short split factor across all real damping primes. -/
theorem split_list (hm : 3 ≤ m) (H : Divisor q m n) (h : SplitFactor q m n)
    (hs : Short q.val m n) : q.val = 5 ∧ m = 5 ∧ n = 11 := by
  obtain ⟨hq, rfl | rfl⟩ := split_range hm h hs
  · exact ⟨hq, rfl, only_eleven H (hs.2 (by omega))⟩
  · have hn := hs.2 (by omega)
    exact (no_fifteen hq H (by omega)).elim


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
