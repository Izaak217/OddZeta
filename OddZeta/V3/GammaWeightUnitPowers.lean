module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary full-rank criterion at exact denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


open DirichletCharacter

variable {N m p : ℕ} [NeZero N] [NeZero m]

/-- A finite list of congruence tests. At each prime dividing N, reduce
modulo the largest divisor of N coprime to the prime. -/
def MinusOne (N : ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, ∃ k : ℕ, (p : ZMod (ordCompl[p] N))^k = -1

/-- No odd character line can disappear precisely under these congruence tests. -/
theorem all_survive : (∀ χ : Band N 2, Survives χ) ↔ MinusOne N := by
  constructor
  · intro h p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    let m := ordCompl[p] N
    have : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
    have hm : m ∣ N := Nat.ordCompl_dvd N p
    have hc : p.Coprime m := Nat.coprime_ordCompl hpr (NeZero.ne N)
    apply (odd_test hc).mpr
    intro χ ho
    obtain ⟨hs,hv⟩ := inflated_value hm hc χ
    rw [← hv]
    let ψ : Band N 2 := ⟨changeLevel hm χ,by rw [hs,ho]; norm_num⟩
    apply h ψ p
    refine mem_sdiff.mpr ⟨hp,fun hd ↦ ?_⟩
    have hd' : p ∣ (changeLevel hm χ).conductor := Nat.dvd_of_mem_primeFactors hd
    rw [conductor_changeLevel] at hd'
    exact (hpr.coprime_iff_not_dvd.mp hc) (hd'.trans χ.conductor_dvd_level)
  · intro h χ p hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hd : ¬p ∣ χ.val.conductor := fun hd ↦ (mem_sdiff.mp hp).2
      (Nat.mem_primeFactors.mpr ⟨hpr,hd,conductor_ne χ.val⟩)
    have hm := Nat.dvd_ordCompl_of_dvd_not_dvd χ.val.conductor_dvd_level hd
    apply (odd_test (hpr.coprime_iff_not_dvd.mpr hd)).mp _ χ.val.primitiveCharacter
    · rw [primitive_sign,χ.property]
      norm_num
    obtain ⟨k,hk⟩ := h p (mem_sdiff.mp hp).1
    refine ⟨k,?_⟩
    have he := congrArg (ZMod.castHom hm (ZMod χ.val.conductor)) hk
    rwa [map_pow,map_natCast,map_neg,map_one] at he

/-- A full section of reduced fractions is independent exactly when each
prime dividing N has a power equal to minus one modulo the prime-free part. -/
theorem half_iff_minus_one (hn : 3 ≤ N) :
    LinearIndependent ℚ (unitWeight (N := N) ∘ rep) ↔ MinusOne N :=
  (half_iff hn).trans all_survive
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
