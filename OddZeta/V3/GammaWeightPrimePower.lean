module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitLifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact denominator prime-power space and its half system · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ}

/-- Reduce any numerator to a primitive one at a divisor m. Both the
common factor and the smaller denominator are retained in the data. -/
theorem reduced (a : Num N) :
    ∃ m k w : ℕ, 1 < m ∧ 0 < k ∧ m*k = N ∧ w < m ∧ w.Coprime m ∧ a.val = k*w := by
  let k := a.val.gcd N
  have hk : 0 < k := Nat.gcd_pos_of_pos_left N (pos a)
  obtain ⟨w,hw⟩ := Nat.gcd_dvd_left a.val N
  obtain ⟨m,hm⟩ := Nat.gcd_dvd_right a.val N
  change a.val = k*w at hw
  change N = k*m at hm
  have hl : w < m := by
    have ht := lt a
    rw [hw,hm] at ht
    exact (Nat.mul_lt_mul_left hk).mp ht
  have hw' : 0 < w := by
    by_contra! h
    have := pos a
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hw
    omega
  refine ⟨m,k,w,by omega,hk,
    (Nat.mul_comm _ _).trans hm.symm,hl,?_,hw⟩
  change w.gcd m = 1
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [mul_one,← Nat.gcd_mul_left,← hw,← hm]

variable [NeZero N]

omit [NeZero N] in
/-- Prime-power levels lose no odd directions on restriction to the
numerators coprime to the level. -/
theorem all_le (h : IsPrimePow N) :
    span ℚ (Set.range (weight (N := N))) ≤ span ℚ (Set.range (unitWeight (N := N))) := by
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨m,k,w,hm,hk,he,hw,hc,ha⟩ := reduced a
  subst N
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨hk.ne'⟩
  apply lift_span h (w : ZMod m) _ hm a
  · rwa [ZMod.val_natCast_of_lt hw]
  · rwa [ZMod.val_natCast_of_lt hw]

/-- A primitive numerator and its opposite give opposite rational weights. -/
theorem unit_neg [Nontrivial (ZMod N)] (u : (ZMod N)ˣ) :
    unitWeight (-u) = -unitWeight u := by
  funext v
  have he : unitWeight (-u) v = unitWeight u (-v) := by
    simp only [unitWeight,mul_neg,neg_mul]
  rw [he,unit_eq,Pi.neg_apply,weight,weight,H_neg,Int.cast_neg]

/-- The canonical representatives account for every primitive direction. -/
theorem half_span (hn : 3 ≤ N) :
    span ℚ (Set.range (unitWeight (N := N) ∘ rep)) = span ℚ (Set.range (unitWeight (N := N))) := by
  have : Fact (2 < N) := ⟨hn⟩
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  apply le_antisymm (span_mono (Set.range_comp_subset_range _ _))
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  obtain ⟨⟨i,a⟩,rfl⟩ := signed_surjective (ZMod.neg_one_ne_one (n := N)) u
  cases i
  · exact subset_span ⟨a,rfl⟩
  · change unitWeight (-rep a) ∈ _
    rw [unit_neg]
    exact neg_mem (subset_span ⟨a,rfl⟩)

/-- Canonical primitive representatives are independent whenever N is a
prime power of size at least three. -/
theorem half_independent (h : IsPrimePow N) (hn : 3 ≤ N) :
    LinearIndependent ℚ (unitWeight (N := N) ∘ rep) := by
  have : Fact (2 < N) := ⟨hn⟩
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  have hs : span ℚ (Set.range (unitWeight (N := N))) =
      span ℚ (Set.range (weight (N := N))) := by
    apply le_antisymm _ (all_le h)
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact subset_span ⟨numerator u,(unit_eq u).symm⟩
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,half_span hn,hs,rank hn]
  have hc := half_card (ZMod.neg_one_ne_one (n := N))
  omega

end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
