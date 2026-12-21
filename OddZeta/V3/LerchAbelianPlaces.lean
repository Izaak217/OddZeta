module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianLog
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Algebraic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All finite places of the field of algebraic numbers · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open IsLocalRing

/-- An actual nonarchimedean place over a specified rational prime. -/
structure Place where
  /-- Rational residue characteristic. -/
  p : Nat.Primes
  /-- The valuation ring in the whole algebraic closure. -/
  A : ValuationSubring AlgNumbers
  /-- This ring lies over the displayed prime. -/
  above : A.valuation (p.val : AlgNumbers) < 1

/-- A nonintegral algebraic number is excluded from a valuation ring. -/
theorem excluded {x : AlgNumbers} (hx : ¬ IsIntegral ℤ x) :
    ∃ A : ValuationSubring AlgNumbers, x ∉ A := by
  have h : x ∉ (integralClosure ℤ AlgNumbers).toSubring := hx
  obtain ⟨A,-,ha⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  exact ⟨A,ha⟩

/-- Reduction of a natural number detects precisely the strict valuation ideal. -/
theorem residue_nat (A : ValuationSubring AlgNumbers) (n : ℕ) :
    (n : ResidueField A) = 0 ↔ A.valuation (n : AlgNumbers) < 1 := by
  rw [← map_natCast (IsLocalRing.residue A),residue_eq_zero_iff,A.valuation_lt_one_iff]
  simp

/-- Every rational prime occurs, including two. -/
theorem place_exists (p : Nat.Primes) : ∃ r : Place, r.p = p := by
  have hn : ¬ IsIntegral ℤ ((p.val : AlgNumbers)⁻¹) := by
    intro h
    obtain ⟨z,hz⟩ := h.mem_range_ratCast_iff.mp
      ⟨(p.val : ℚ)⁻¹, by simp⟩
    have he : (z : AlgNumbers) * (p.val : AlgNumbers) = 1 := by
      rw [hz,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero)]
    have ht : z * (p.val : ℤ) = 1 := by exact_mod_cast he
    have hu : z.natAbs * p.val = 1 := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] using congrArg Int.natAbs ht
    exact p.property.ne_one (Nat.eq_one_of_dvd_one ⟨_,(Nat.mul_comm _ _).trans hu |>.symm⟩)
  obtain ⟨A,hA⟩ := excluded hn
  refine ⟨⟨p,A,?_⟩,rfl⟩
  rw [A.valuation.val_lt_one_iff (Nat.cast_ne_zero.mpr p.property.ne_zero),
    ← not_le, A.valuation_le_one_iff]
  exact hA

/-- A reference place is selected separately in each fiber. -/
def reference (p : Nat.Primes) : Place := (place_exists p).choose

/-- The selected place lies over its assigned prime. -/
theorem reference_above (p : Nat.Primes) : (reference p).p = p := (place_exists p).choose_spec

namespace Place

variable (r : Place)

/-- The prime under the place is exactly the residue characteristic. -/
theorem characteristic : CharP (ResidueField r.A) r.p.val :=
  (CharP.charP_iff_prime_eq_zero r.p.property).mpr ((residue_nat _ _).mpr r.above)

/-- A natural number prime to the residue characteristic is a local unit. -/
theorem unit_nat {n : ℕ} (hn : ¬r.p.val ∣ n) : r.A.valuation (n : AlgNumbers) = 1 := by
  have := r.characteristic
  have ht : ¬r.A.valuation (n : AlgNumbers) < 1 := by
    rw [← residue_nat,CharP.cast_eq_zero_iff (ResidueField r.A) r.p.val]
    exact hn
  exact le_antisymm ((r.A.valuation_le_one_iff _).mpr (natCast_mem _ _)) (not_lt.mp ht)

/-- The multiplicative value of every positive integer is a power of the
value of the residue characteristic. -/
theorem power_nat (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, r.A.valuation (n : AlgNumbers) = r.A.valuation (r.p.val : AlgNumbers) ^ m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : r.p.val ∣ n
    · obtain ⟨m,hm⟩ := ih (n / r.p.val) (Nat.div_lt_self (Nat.pos_of_ne_zero hn)
        r.p.property.one_lt) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
          r.p.property.pos).ne'
      refine ⟨m+1,?_⟩
      rw [pow_succ,← hm,← map_mul,← Nat.cast_mul,Nat.div_mul_cancel hd]
    · exact ⟨0,by rw [pow_zero, r.unit_nat hd]⟩

end Place

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
