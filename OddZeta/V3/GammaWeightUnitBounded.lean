module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded elementary test for complete sections · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N m p : ℕ} [NeZero N] [NeZero m]

/-- At most one complete unit orbit has to be checked. -/
theorem bounded_power (hc : p.Coprime m) :
    (∃ k : ℕ, (p : ZMod m)^k = -1) ↔
      ∃ k ∈ Finset.range m.totient, m ∣ p^k + 1 := by
  have he (k : ℕ) : (p : ZMod m)^k = -1 ↔ m ∣ p^k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      eq_neg_iff_add_eq_zero]
  refine ⟨fun ⟨k,hk⟩ ↦ ?_,fun ⟨k,_,hk⟩ ↦ ⟨k,(he k).mpr hk⟩⟩
  let u := ZMod.unitOfCoprime p hc
  have hcard : orderOf u ≤ m.totient := by
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_le_card_univ
  refine ⟨k % orderOf u,mem_range.mpr
    ((Nat.mod_lt _ (orderOf_pos u)).trans_le hcard),(he _).mp ?_⟩
  have h := congrArg Units.val (pow_mod_orderOf u k)
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,show u.val = (p : ZMod m) from ZMod.coe_unitOfCoprime _ _] at h
  exact h.trans hk

/-- A test with only integer divisibility and bounded quantifiers. -/
def FullTest (N : ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, ∃ k ∈ Finset.range (ordCompl[p] N).totient, (ordCompl[p] N) ∣ p^k + 1

/-- The elementary test is equivalent to the cyclic subgroup condition. -/
theorem test_iff : FullTest N ↔ MinusOne N := by
  unfold FullTest MinusOne
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  have : NeZero (ordCompl[p] N) := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
  exact (bounded_power
    (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp) (NeZero.ne N))).symm

/-- Full column independence at exact denominator has a bounded test. -/
theorem half_iff_test (hn : 3 ≤ N) :
    LinearIndependent ℚ (unitWeight (N := N) ∘ rep) ↔ FullTest N :=
  (half_iff_minus_one hn).trans test_iff.symm
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
