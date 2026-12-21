module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive ideal mass and the common denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


/-- A lower bound for the full norm and an upper bound m₀ᵈ on its nonprimitive
factor give the lower bound for the primitive part, with an arbitrary multiplier B. -/
theorem primitive_mass {A B : ℝ} {d m m₀ o P bad : ℕ}
    (hm : 0 < m₀) (hB : 0 ≤ B)
    (hfull : (A - 1) ^ (d * o) ≤ ((P * bad : ℕ) : ℝ))
    (hbad : bad ∣ m₀ ^ d)
    (hbound : B * m ≤ (A - 1) ^ o / m₀) :
    (B * m) ^ d ≤ (P : ℝ) := by
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have hbad' : (bad : ℝ) ≤ (m₀ : ℝ) ^ d := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hm d) hbad
  have hpow := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hm').mp hbound) d
  rw [mul_pow, ← pow_mul, Nat.mul_comm o d] at hpow
  rw [Nat.cast_mul] at hfull
  apply le_of_mul_le_mul_right _ (pow_pos hm' d)
  exact (hpow.trans hfull).trans (mul_le_mul_of_nonneg_left hbad' (Nat.cast_nonneg _))

/-- Collect pairwise separated primitive ideal contributions. A single factor B
is retained even when there are many maximal orders, since their least common
multiple divides their product. -/
theorem maximal_mass {d M e : ℕ} {B : ℝ}
    (hd : 0 < d) (he : 0 < e) (hB : 1 ≤ B) (S : Finset ℕ) (hne : S.Nonempty)
    (hpos : ∀ m ∈ S, 0 < m) (hM : M ∣ S.lcm id) (P : ℕ → ℕ)
    (hl : ∀ m ∈ S, (B * m) ^ d ≤ (P m : ℝ))
    (hu : (∏ m ∈ S, P m) ∣ e ^ d) : B * M ≤ (e : ℝ) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hm : (M : ℝ) ≤ ∏ m ∈ S, (m : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Finset.prod_pos hpos) (hM.trans (S.lcm_dvd_prod id))
  have hB' := pow_le_pow_right₀ hB (card_pos.mpr hne)
  rw [pow_one] at hB'
  have ht : B * M ≤ ∏ m ∈ S, (B * m : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    exact mul_le_mul hB' hm (by positivity) (by positivity)
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  refine (pow_le_pow_left₀ (by positivity) ht d).trans ?_
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun m _ => by positivity) hl).trans ?_
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (pow_pos he d) hu

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
