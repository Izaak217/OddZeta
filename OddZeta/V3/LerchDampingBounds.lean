module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingMass
public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform lower bounds from the degree and Euler totient · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


/-- The loss of two in n ≤ 2φ(n)² is used only on the even prime-power factor. -/
theorem totient_square (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp]
    have hp' := hp.two_le
    have ht : p ^ k ≤ (p ^ k) ^ 2 := by
      have h : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
      nlinarith
    have h2 : p ≤ 2 * (p - 1) ^ 2 := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ p)
      nlinarith [Nat.one_le_iff_ne_zero.mpr (show p - 1 ≠ 0 by omega)]
    constructor
    · rw [pow_succ, mul_pow, mul_left_comm]
      exact Nat.mul_le_mul ht h2
    · intro ho
      have hn : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr ho) (even_two.pow_of_ne_zero (Nat.succ_ne_zero _))
      have h3 : p ≤ (p - 1) ^ 2 := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ p)
        have h : 2 ≤ p - 1 := by omega
        nlinarith
      rw [pow_succ, mul_pow]
      exact Nat.mul_le_mul ht h3
  | coprime a b _ _ hab ia ib =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · rcases Nat.even_or_odd a with ha | ha
      · have hb := Nat.coprime_two_left.mp (hab.coprime_dvd_left ha.two_dvd)
        rw [← mul_assoc]
        exact Nat.mul_le_mul ia.1 (ib.2 hb)
      · rw [mul_left_comm]
        exact Nat.mul_le_mul (ia.2 ha) ib.1
    · intro ho
      exact Nat.mul_le_mul (ia.2 (Nat.odd_mul.mp ho).1) (ib.2 (Nat.odd_mul.mp ho).2)

/-- Elementary fourth-power estimate starting at totient two. -/
theorem growth_sixteen (u : ℕ) (hu : 2 ≤ u) : 16 * u ^ 4 ≤ 16 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      _ ≤ 16 * (2 * n) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 16 * n ^ 4 * 16 := by ring
      _ ≤ _ := by rw [pow_succ 16 n]; exact Nat.mul_le_mul_right 16 ih

/-- The bound after allowing all bad primes dividing m as losses. -/
theorem growth_general (m : ℕ) (hm : 0 < m) : 3 * m * m ≤ 16 ^ m.totient := by
  by_cases h : m.totient ≤ 1
  · have hu := Nat.totient_pos.mpr hm
    have h2 := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_two_of_totient_le_one hm h)
    rw [show m.totient = 1 by omega, pow_one]
    nlinarith
  · refine le_trans ?_ (growth_sixteen _ (by omega))
    have he := (totient_square m).1
    calc
      _ ≤ 3 * (2 * m.totient ^ 2) * (2 * m.totient ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (m.totient ^ 4)]

/-- The general degree-d part of (3) with no finite exceptions. -/
theorem large_orbit {A : ℝ} {m m₀ o d : ℕ} (hm : 0 < m)
    (h₀ : 0 < m₀) (hbad : m₀ ≤ m) (ho : m.totient ≤ d * o)
    (hA : 1 + (16 : ℝ) ^ d ≤ A) :
    3 * (m : ℝ) ≤ (A - 1) ^ o / m₀ := by
  rw [le_div_iff₀ (by positivity)]
  have he := le_trans (Nat.mul_le_mul_left (3 * m) hbad) (growth_general m hm)
  have ht : 3 * (m : ℝ) * m₀ ≤ 16 ^ m.totient := by exact_mod_cast he
  refine (ht.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) ho)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
