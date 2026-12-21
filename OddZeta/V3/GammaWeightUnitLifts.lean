module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightSaw
public import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive numerators at prime-power levels span every numerator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- A rational weight indexed directly by a unit, hence a numerator with
exactly the specified denominator. -/
def unitWeight (u v : (ZMod N)ˣ) : ℚ :=
  ((N : ℤ) - 2 * ((v*u).val.val : ℤ) : ℤ)

/-- Agreement with the all-numerators convention at a unit argument. -/
theorem unit_eq [Nontrivial (ZMod N)] (u : (ZMod N)ˣ) :
    unitWeight u = weight (numerator u) := by
  funext v
  rw [unitWeight,weight,H,numerator,Units.val_mul,ZMod.natCast_zmod_val]

/-- At a prime power all lifts from any nontrivial divisor preserve
primitivity. This fails in general when a new prime is introduced. -/
theorem lifts_are_units (h : IsPrimePow (m*k)) {a : ZMod m} (ha : a.val.Coprime m)
    (hm : 1 < m) (j : ZMod k) : IsUnit (lift (a,j)) := by
  rw [← ZMod.natCast_zmod_val (lift (a,j)),ZMod.isUnit_iff_coprime,lift_val]
  apply Nat.coprime_of_dvd
  intro p hp hd hpN
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hm.ne'
  obtain ⟨t,_,ht⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  have he : p = q := (ht _ ⟨hp,hpN⟩).trans
    (ht _ ⟨hq,dvd_mul_of_dvd_left hqm k⟩).symm
  subst p
  have hv : q ∣ a.val := (Nat.dvd_add_left (dvd_mul_of_dvd_left hqm j.val)).mp hd
  exact hq.coprime_iff_not_dvd.mp (ha.symm.of_dvd_left hqm) hv

/-- At the lower primitive modulus every weight is the sum of its unit
lifts at the original level. The equality is over the rationals. -/
theorem lift_span (h : IsPrimePow (m*k)) (a : ZMod m)
    (ha : a.val.Coprime m) (hm : 1 < m) (b : Num (m*k))
    (hb : b.val = k*a.val) :
    weight b ∈ span ℚ (Set.range (unitWeight (N := m*k))) := by
  let u := fun j : ZMod k ↦ (lifts_are_units h ha hm j).unit
  have h0 : b.val = (multiple k a).val := hb.trans (multiple_val _ _).symm
  have he : weight b = ∑ j, unitWeight (u j) := by
    funext v
    apply Rat.cast_injective (α := ℂ)
    have ht := Dist.sum_lifts (k := k) (Dist.conjugate_mem v) a
    have hh : (b.val : ZMod (m*k)) = multiple k a := by rw [h0,ZMod.natCast_zmod_val]
    rw [← hh,Dist.conjugate_num] at ht
    rw [Finset.sum_apply,Rat.cast_sum]
    refine ht.symm.trans (sum_congr rfl fun j _ ↦ ?_)
    have : Nontrivial (ZMod (m*k)) := ZMod.nontrivial_iff.mpr (by
      have := NeZero.pos k
      exact (hm.trans_le (Nat.le_mul_of_pos_right m this)).ne')
    rw [unit_eq,← show (u j).val = lift (a,j) from rfl,
      ← ZMod.natCast_zmod_val (u j).val]
    exact Dist.conjugate_num v (numerator (u j))
  rw [he]
  exact sum_mem fun j _ ↦ subset_span ⟨u j,rfl⟩

end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
