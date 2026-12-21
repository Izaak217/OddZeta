module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sharper quadratic-field threshold and its short list · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


/-- At the larger totients the quadratic-field estimate follows by a uniform
induction. The integer form keeps all comparisons exact. -/
theorem growth_twenty_one (u : ℕ) (hu : 8 ≤ u) :
    (16 * u ^ 4) ^ 2 ≤ 21 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 4 * (n + 1) ≤ 5 * n := by omega
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 4 ^ 8)
    calc
      _ = (16 * (4 * (n + 1)) ^ 4) ^ 2 := by ring
      _ ≤ (16 * (5 * n) ^ 4) ^ 2 := by gcongr
      _ = (16 * n ^ 4) ^ 2 * 5 ^ 8 := by ring
      _ ≤ 21 ^ n * (21 * 4 ^ 8) := Nat.mul_le_mul ih (by decide)
      _ = _ := by rw [pow_succ 21 n, mul_assoc]

/-- The exact finite check needed after the totient bound, using kernel reduction. -/
theorem short_list (m : ℕ) (hm : 0 < m) (hu : m.totient < 8) :
    m ≤ 2 ∨ m ∈ ({3, 4, 6} : Finset ℕ) ∨
      (4 ≤ m.totient ∧ m ≤ 12) ∨ (6 ≤ m.totient ∧ m ≤ 18) := by
  by_cases h2 : m ≤ 2
  · exact .inl h2
  obtain ⟨u, he⟩ := Nat.totient_even (by omega : 2 < m)
  have h6 : m.totient ≤ 6 := by omega
  have h72 : m ≤ 72 := by
    refine (totient_square m).1.trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 2)
  have test : ∀ n : Fin 73, 0 < n.val → n.val.totient ≤ 6 →
      n.val ≤ 2 ∨ n.val ∈ ({3, 4, 6} : Finset ℕ) ∨
        (4 ≤ n.val.totient ∧ n.val ≤ 12) ∨ (6 ≤ n.val.totient ∧ n.val ≤ 18) := by
    decide +kernel
  exact test ⟨m, by omega⟩ hm h6

/-- Integer form of (3) in degree two. The only extra input is the absence of
bad odd primes at a singleton orbit of order 3, 4 or 6. -/
theorem quadratic_integer {m m₀ o : ℕ} (hm : 0 < m) (hbad : m₀ ≤ m)
    (ho : m.totient ≤ 2 * o)
    (hs : o = 1 → m ∈ ({3, 4, 6} : Finset ℕ) → m₀ = 1) :
    3 * m * m₀ ≤ 21 ^ o := by
  have hp := Nat.totient_pos.mpr hm
  have ho1 : 1 ≤ o := by omega
  have hsq : 3 * m * m₀ ≤ 3 * m * m := Nat.mul_le_mul_left _ hbad
  by_cases hu : 8 ≤ m.totient
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    rw [← pow_mul, Nat.mul_comm o]
    refine le_trans ?_ ((growth_twenty_one _ hu).trans (Nat.pow_le_pow_right (by decide) ho))
    apply Nat.pow_le_pow_left
    refine hsq.trans ?_
    have ht := (totient_square m).1
    calc
      _ ≤ 3 * (2 * m.totient ^ 2) * (2 * m.totient ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (m.totient ^ 4)]
  rcases short_list m hm (by omega) with h | h | ⟨h, hb⟩ | ⟨h, hb⟩
  · exact le_trans (by nlinarith : 3 * m * m₀ ≤ 21 ^ 1)
      (Nat.pow_le_pow_right (by decide) ho1)
  · have hb : m ≤ 6 := by simp only [mem_insert, mem_singleton] at h; omega
    by_cases h1 : o = 1
    · rw [h1, hs h1 h, mul_one, pow_one]
      omega
    · exact le_trans (by nlinarith : 3 * m * m₀ ≤ 21 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega))
  · exact le_trans (by nlinarith : 3 * m * m₀ ≤ 21 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact le_trans (by nlinarith : 3 * m * m₀ ≤ 21 ^ 3)
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- The quadratic-field threshold A ≥ 22. -/
theorem quadratic_orbit {A : ℝ} {m m₀ o : ℕ} (hm : 0 < m)
    (h₀ : 0 < m₀) (hbad : m₀ ≤ m) (ho : m.totient ≤ 2 * o)
    (hs : o = 1 → m ∈ ({3, 4, 6} : Finset ℕ) → m₀ = 1)
    (hA : 22 ≤ A) : 3 * (m : ℝ) ≤ (A - 1) ^ o / m₀ := by
  rw [le_div_iff₀ (by positivity)]
  have ht : 3 * (m : ℝ) * m₀ ≤ 21 ^ o := by
    exact_mod_cast quadratic_integer hm hbad ho hs
  exact ht.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
