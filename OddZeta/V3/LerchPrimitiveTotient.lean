module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A cubic totient estimate for admissible conductors · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


/-- The only prime losses in the cubic totient estimate occur at 2 and 3. -/
def loss (p : ℕ) (a : ℚ) (n : ℕ) : ℚ := if p ∣ n then a else 1

/-- The local loss is multiplicative at coprime arguments. -/
theorem loss_mul {p m n : ℕ} (hp : p.Prime) (a : ℚ) (hc : m.Coprime n) :
    loss p a (m * n) = loss p a m * loss p a n := by
  simp only [loss, hp.dvd_mul]
  by_cases hm : p ∣ m
  · have hn : ¬p ∣ n := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hm h hc
    simp [hm, hn]
  · simp [hm]

/-- Cubic bound with the exact two exceptional-prime losses. -/
theorem totient_cost (n : ℕ) :
    (n : ℚ) ^ 2 ≤ loss 2 4 n * loss 3 (9 / 8) n * ((n.totient : ℚ) ^ 3) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num [loss]
  | one => norm_num [loss]
  | prime_pow p k hp hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hl : (1 : ℚ) ≤ loss 2 4 (p ^ (k + 1)) := by unfold loss; split <;> norm_num
    have hr : (1 : ℚ) ≤ loss 3 (9 / 8) (p ^ (k + 1)) := by unfold loss; split <;> norm_num
    have h₂ : (p : ℚ) ^ 2 ≤ loss 2 4 (p ^ (k + 1)) * loss 3 (9 / 8) (p ^ (k + 1)) *
        ((p - 1 : ℕ) : ℚ) ^ 3 := by
      by_cases he : p = 2
      · subst p
        have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
        simp only [loss, ite_eq_left hd]
        split <;> norm_num
      by_cases he' : p = 3
      · subst p
        have hd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
        simp only [loss, ite_eq_left hd]
        split <;> norm_num
      have hp' := hp.two_le
      have hn : 4 ≤ p := by omega
      have hsub : (3 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 3 ≤ p - 1 by omega)
      have heq : (p : ℚ) = ((p - 1 : ℕ) : ℚ) + 1 := by
        exact_mod_cast (show p = p - 1 + 1 by omega)
      have hbase : (p : ℚ) ^ 2 ≤ ((p - 1 : ℕ) : ℚ) ^ 3 := by
        rw [heq]
        nlinarith [mul_nonneg (sub_nonneg.mpr hsub)
          (sq_nonneg (((p - 1 : ℕ) : ℚ) + 1))]
      exact hbase.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hl hr))
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
    have hpow : ((p : ℚ) ^ k) ^ 2 ≤ ((p : ℚ) ^ k) ^ 3 :=
      pow_le_pow_right₀ (one_le_pow₀ hp1) (by decide)
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ (p : ℚ) k,
      mul_pow, mul_pow]
    refine (mul_le_mul hpow h₂ (by positivity) (by positivity)).trans_eq ?_
    ring
  | coprime a b _ _ hc ha hb =>
    rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow,
      loss_mul Nat.prime_two _ hc, loss_mul Nat.prime_three _ hc]
    refine (mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)).trans_eq ?_
    ring

/-- Uniform cubic estimate used before imposing the restriction modulo four. -/
theorem totient_global (n : ℕ) : 2 * n ^ 2 ≤ 9 * n.totient ^ 3 := by
  have h := totient_cost n
  have h' : (2 : ℚ) * n ^ 2 ≤ 9 * (n.totient : ℚ) ^ 3 := by
    unfold loss at h
    split_ifs at h <;> nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℚ) n.totient) 3]
  exact_mod_cast h'

/-- Improved estimate at odd and four-divisible conductors. -/
theorem totient_admissible {n : ℕ} (hn : Odd n ∨ 4 ∣ n) :
    4 * n ^ 2 ≤ 9 * n.totient ^ 3 := by
  rcases hn with ho | ⟨d, rfl⟩
  · have h := totient_cost n
    have h' : (4 : ℚ) * n ^ 2 ≤ 9 * (n.totient : ℚ) ^ 3 := by
      have hd : ¬2 ∣ n := Nat.not_even_iff_odd.mpr ho ∘ even_iff_two_dvd.mpr
      unfold loss at h
      rw [ite_eq_right hd] at h
      split at h <;> nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℚ) n.totient) 3]
    exact_mod_cast h'
  · rw [show 4 * d = 2 * (2 * d) by omega, Nat.totient_two_mul_of_even (even_two.mul_right d)]
    nlinarith [totient_global (2 * d)]


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
