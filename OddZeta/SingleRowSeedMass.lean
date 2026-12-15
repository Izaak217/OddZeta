module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSeed
public import OddZeta.SingleRowWeight
/-! # OddZeta.SingleRowSeedMass · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- An explicit linear upper bound for the logarithm of an lcm. -/
theorem lcm_cost (n : ℕ) : log n.lcmUpto ≤ 7 * n := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (by positivity))

/-- Prime supports of the two smaller rational seeds at index m. The
uncarried case m=0 is impossible on this grid. -/
noncomputable def seedPrimes (m : ℕ) : Finset ℕ :=
  obstruct (carrySeed m) ∪ if m=0 then ∅ else obstruct (Kernel.Den.seed m)

/-- Explicit uniform weight per smaller index. -/
noncomputable def seedCost : ℝ := 600 + 4*zetaReal 7

/-- Positivity of the seed constant. -/
theorem seedCost_pos : 0 < seedCost := by
  have := zetaReal_pos (by decide : 1 < 7)
  unfold seedCost
  positivity

/-- The carried seed has a linear logarithmic support bound at every m. -/
theorem carried_mass (m : ℕ) : mass (obstruct (carrySeed m)) ≤ 128*((m:ℝ)+1) := by
  have h := obstruct_mass (carrySeed_pos m) (pow_pos (Nat.lcmUpto_pos _) _)
    (carried_clear m) (carried_size m)
  rw [log_pow,Nat.cast_pow,log_pow] at h
  have ht := lcm_cost (2*m+1)
  push_cast at h ht
  linarith only [h,ht,log_le_self (by positivity : (0:ℝ) ≤ 4*((m:ℝ)+1))]

/-- The smaller uncarried row has linear support weight, including all its
denominator primes. -/
theorem regular_mass (m : ℕ) :
    mass (if m=0 then ∅ else obstruct (Kernel.Den.seed m)) ≤
      4*zetaReal 7 + 252*((m:ℝ)+1) := by
  split
  · have := zetaReal_pos (by decide : 1 < 7)
    rw [mass,sum_empty]
    positivity
  next hm =>
    unfold Kernel.Den.seed
    have h := obstruct_mass (smaller_pos m (by omega)) (smooth_pos m)
      (smooth_row (by omega) (by omega)) (regular_size m)
    rw [smooth,Nat.cast_mul,log_mul (by norm_num)
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))),Nat.cast_pow,log_pow] at h
    have ht := lcm_cost (2*m)
    have hp := zetaReal_pos (by decide : 1 < 7)
    push_cast at h ht
    linarith only [h,ht,log_le_self (show (0:ℝ) ≤ 60 by norm_num),
      log_le_self (by positivity : (0:ℝ) ≤ 4*zetaReal 7)]

/-- Joint logarithmic support of both seeds at a single quotient. -/
theorem seed_mass (m : ℕ) : mass (seedPrimes m) ≤ seedCost*((m:ℝ)+1) := by
  have hp := zetaReal_pos (by decide : 1 < 7)
  rw [seedPrimes,seedCost]
  refine (mass_union_le (Subset.refl _)).trans ((add_le_add (carried_mass m) (regular_mass m)).trans ?_)
  nlinarith only [hp,Nat.cast_nonneg (α:=ℝ) m]

/-- Subadditivity of prime weight for finite unions of supports. -/
theorem mass_biUnion (I : Finset ℕ) (S : ℕ → Finset ℕ) :
    mass (I.biUnion S) ≤ ∑ i ∈ I, mass (S i) := by
  induction I using Finset.induction_on with
  | empty => simp [mass]
  | @insert m I hm ih =>
    rw [biUnion_insert,sum_insert hm]
    exact (mass_union_le (Subset.refl _)).trans (add_le_add le_rfl ih)

/-- The simultaneous exclusion of all quotients below M costs at most
a constant times M squared, independent of the original block length. -/
theorem seed_total (M : ℕ) : mass ((range M).biUnion seedPrimes) ≤ seedCost*M^2 := by
  refine (mass_biUnion _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range M, seedCost*M := by
      apply sum_le_sum
      intro m hm
      exact (seed_mass m).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast mem_range.mp hm) seedCost_pos.le)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end OddZeta.SingleRow

#lint+ docBlameThm

