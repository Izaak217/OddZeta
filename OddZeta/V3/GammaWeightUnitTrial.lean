module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Checking reduced sections by bounded natural arithmetic · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ} [NeZero N]

/-- A bounded test using only powers, divisibility and the primality of
divisors of the level, with no character or factorization calculations. -/
def Trial (N : ℕ) : Prop :=
  ∀ p ∈ Finset.range (N+1), p ∣ N → p.Prime →
    ∃ k ∈ Finset.range N, N ∣ p^N * (p^k + 1)

/-- The leading factor p^N absorbs the entire p-part of N and is a unit
at the remaining primes. -/
theorem trial_iff : Trial N ↔ FullTest N := by
  constructor
  · intro h
    apply test_iff.mpr
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨k,_,hk⟩ := h p (mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (NeZero.pos N) hd))) hd hpr
    have hc := (Nat.coprime_ordCompl hpr (NeZero.ne N)).symm.pow_right N
    refine ⟨k,?_⟩
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_pow,← Nat.cast_one (R := ZMod (ordCompl[p] N)),
      ← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact hc.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd N p).trans hk)
  · intro h p _ hd hp
    obtain ⟨k,hk,he⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne N⟩)
    have hb : N.factorization p ≤ N :=
      (Nat.le_mul_of_pos_left _ hp.pos).trans Nat.mul_factorization_le
    refine ⟨k,mem_range.mpr ((mem_range.mp hk).trans_le
      ((Nat.totient_le _).trans (Nat.ordCompl_le _ _))),?_⟩
    have hh := mul_dvd_mul (pow_dvd_pow p hb) he
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at hh
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
