module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first exceptional reduced denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


/-- The prime 2 at level 14 misses minus one already modulo 7. -/
theorem fourteen_fails : ¬FullTest 14 := by
  intro h
  have he := h 2 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩)
  have hg : ordCompl[2] 14 = 7 :=
    Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two (by decide : ¬2 ∣ 7)
  rw [hg,Nat.totient_prime (by decide : Nat.Prime 7)] at he
  exact (by decide : ¬∃ k ∈ Finset.range (7-1), 7 ∣ 2^k + 1) he

/-- Two distinct prime factors by themselves impose no rank loss. -/
theorem fifteen_passes : FullTest 15 := by
  apply trial_iff.mp
  unfold Trial
  decide

/-- Every nondegenerate smaller level has independent full sections. -/
theorem before_fourteen (N : ℕ) (hl : 3 ≤ N) (hu : N < 14) : FullTest N := by
  have : NeZero N := ⟨by omega⟩
  apply trial_iff.mp
  have h : ∀ n ∈ Finset.Ico 3 14, Trial n := by
    unfold Trial
    decide
  exact h N (Finset.mem_Ico.mpr ⟨hl,hu⟩)
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
