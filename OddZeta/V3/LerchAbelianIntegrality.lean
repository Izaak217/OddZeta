module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianOrderLaws
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full divisor map detects algebraic units · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open IsLocalRing

/-- Integral algebraic numbers belong to every valuation ring. -/
theorem integral_le (A : ValuationSubring AlgNumbers) {x : AlgNumbers}
    (hx : IsIntegral ℤ x) : A.valuation x ≤ 1 := by
  have : IsIntegrallyClosedIn A.toSubring AlgNumbers :=
    inferInstanceAs (IsIntegrallyClosedIn A AlgNumbers)
  have hs : (integralClosure ℤ AlgNumbers).toSubring ≤ A.toSubring :=
    Subring.integralClosure_le_iff.mpr fun n ↦ by simp
  exact (A.valuation_le_one_iff _).mpr (hs hx)

/-- A single rational denominator bounds the finite places at which a fixed
algebraic number need not be integral. -/
theorem bound (x : AlgNumbers) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ A : ValuationSubring AlgNumbers, A.valuation (n : AlgNumbers) = 1 →
      A.valuation x ≤ 1 := by
  have halg : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨z,hz,hi⟩ := halg.exists_integral_multiple
  refine ⟨z.natAbs,Int.natAbs_ne_zero.mpr hz,fun A h ↦ ?_⟩
  have he := integral_le A hi
  rw [zsmul_eq_mul,map_mul,absolute,h,one_mul] at he
  exact he

/-- No nonintegral element survives all the finite places, since trivial
restriction to the rationals forces the valuation to be trivial. -/
theorem integral_of_le {x : AlgNumbers} (hx : ∀ r : Place, r.A.valuation x ≤ 1) :
    IsIntegral ℤ x := by
  by_contra ht
  obtain ⟨A,hA⟩ := excluded ht
  obtain ⟨n,hn,hb⟩ := bound x
  have he : A.valuation (n : AlgNumbers) < 1 := by
    refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr (natCast_mem _ _)) ?_
    exact fun h ↦ hA ((A.valuation_le_one_iff _).mp (hb A h))
  have hc : ¬ CharZero (ResidueField A) := by
    intro ho
    exact Nat.cast_ne_zero.mpr hn ((residue_nat A n).mpr he)
  rw [CharZero.charZero_iff_forall_prime_ne_zero] at hc
  push Not at hc
  obtain ⟨p,hp,he⟩ := hc
  let r : Place := ⟨⟨p,hp⟩,A,(residue_nat A p).mp he⟩
  exact hA ((A.valuation_le_one_iff _).mp (hx r))

/-- The divisor kernel on numbers consists exactly of global algebraic units. -/
theorem units_iff {x : AlgNumbers} (hx : x ≠ 0) :
    (∀ r : Place, r.ord x = 0) ↔ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  simp_rw [Place.ord_zero_iff _ hx]
  constructor
  · intro h
    exact ⟨integral_of_le fun r ↦ (h r).le,integral_of_le fun r ↦ by
      rw [map_inv₀,h r,inv_one]⟩
  · rintro ⟨hi,hj⟩ r
    exact le_antisymm (integral_le r.A hi) ((r.A.valuation.one_le_val_iff hx).mpr
      (integral_le r.A hj))

/-- The rational-prime support of the divisor is finite, uniformly over
every choice of prolongation of the residue characteristic. -/
theorem finite_support {x : AlgNumbers} (hx : x ≠ 0) :
    ∃ s : Finset Nat.Primes, ∀ r : Place, r.p ∉ s → r.ord x = 0 := by
  obtain ⟨m,hm,ha⟩ := bound x
  obtain ⟨n,hn,hb⟩ := bound x⁻¹
  refine ⟨(m*n).primeFactors.subtype Nat.Prime, fun r hr ↦ ?_⟩
  have hd : ¬r.p.val ∣ m*n :=
    fun h ↦ hr (mem_subtype.mpr (r.p.property.mem_primeFactors h (mul_ne_zero hm hn)))
  apply (r.ord_zero_iff hx).mpr
  exact le_antisymm (ha r.A (r.unit_nat (fun h ↦ hd (dvd_mul_of_dvd_left h _))))
    ((r.A.valuation.one_le_val_iff hx).mpr
      (hb r.A (r.unit_nat (fun h ↦ hd (dvd_mul_of_dvd_right h _)))))

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
