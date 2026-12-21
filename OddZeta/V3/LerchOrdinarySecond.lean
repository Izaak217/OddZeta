module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryWedge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Full exterior rank of the retained ordinary second-order rows · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Boundary
open scoped Classical


namespace Ordinary

variable {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} {J : Finset Index}

/-- A linear relation on every alternating functional, with the weight absorbed. -/
def Relation (D : Places V P) (d : lowPart J 2 → ℂ) : Prop :=
  ∀ L R : Module.Dual ℂ V,
    (∑ i, d i * wedge L R (D.v (i.val.prime.val : ℂ)) (raw D i.val)) = 0

/-- A prime above the current damping denominator cannot divide any smaller
rational factor p - 1. -/
theorem upper_triangular (D : Places V P) (q p : Nat.Primes) (h : p.val ≤ q.val) :
    D.gauge q (total D p) = 0 := by
  have hp := p.property.two_le
  have hn : p.val - 1 ≠ 0 := by omega
  have hd : ¬q.val ∣ p.val - 1 := by
    intro hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    omega
  rw [total_eq, gauge_nat D q hn, Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero]

/-- A prime test in the first slot removes that very prime from the second slot. -/
theorem wedge_prime (D : Places V P) (q : Nat.Primes) (R : Module.Dual ℂ V) (v : V) :
    wedge (D.gauge q) R (D.v (q.val : ℂ)) v = R (D.removePrime q v) := by
  rw [wedge_apply, D.gauge_prime, ite_eq_left rfl, one_mul, Places.removePrime,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    map_sub, map_smul, smul_eq_mul]

namespace Quadratic

variable (A : Quadratic D)

/-- The half-shift test is anti-invariant in the second slot. -/
def odd (q : Nat.Primes) (f : Module.Dual ℂ V) : Module.Dual ℂ V :=
  f.comp (LinearMap.id - A.S q)

/-- Every rational prime vanishes on the anti-invariant test. -/
theorem odd_prime (q p : Nat.Primes) (f : Module.Dual ℂ V) :
    A.odd q f (D.v (p.val : ℂ)) = 0 := by
  change f (D.v (p.val : ℂ) - A.S q (D.v (p.val : ℂ))) = 0
  rw [A.prime, sub_self, map_zero]

/-- Whole shift at this prime vanishes on the same test. -/
theorem odd_total (q : Nat.Primes) (f : Module.Dual ℂ V) : A.odd q f (total D q) = 0 := by
  change f (total D q - A.S q (total D q)) = 0
  rw [A.invariant, sub_self, map_zero]

/-- The half shift is doubled by subtracting its conjugate. -/
theorem odd_difference (q : Nat.Primes) (f : Module.Dual ℂ V) :
    A.odd q f (difference D q) = 2 * f (difference D q) := by
  change f (difference D q - A.S q (difference D q)) = _
  rw [A.anti, sub_neg_eq_add, map_add, two_mul]

end Quadratic

namespace Table

variable (H : Table J) {d : lowPart J 2 → ℂ}

include H in
/-- All half shifts in a second-order relation vanish, including p = 2, 3, 5. -/
theorem half_zero (A : Quadratic D) (h : Relation D d) (i : lowPart J 2)
    (hi : i.val.h = 1) : d i = 0 := by
  let q := i.val.prime
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ (difference_ne D q)
  have ht := h (D.gauge q) (A.odd q f)
  have he (p : Nat.Primes) (v : V) :
      wedge (D.gauge q) (A.odd q f) (D.v (p.val : ℂ)) v =
        (if q = p then 1 else 0) * A.odd q f v := by
    rw [wedge_apply, D.gauge_prime, A.odd_prime, mul_zero, sub_zero]
  rw [sum_eq_single i] at ht
  · rw [he, ite_eq_left (show q = i.val.prime from rfl), one_mul, raw, ite_eq_left hi,
      A.odd_difference] at ht
    exact (mul_eq_zero.mp ht).resolve_right (mul_ne_zero two_ne_zero hf)
  · intro j _ hj
    rw [he]
    by_cases hp : q = j.val.prime
    · have hn : j.val.h ≠ 1 := fun hh => hj (H.ext j i hp.symm (hh.trans hi.symm))
      rw [raw, ite_eq_right hn, ← hp, A.odd_total, mul_zero, mul_zero]
    · rw [ite_eq_right hp, zero_mul, mul_zero]
  · simp

include H in
/-- In the remaining relation a maximal prime is detected by its own valuation
and any functional separating the nonzero rational class modulo this prime. -/
theorem relation_zero (A : Quadratic D) (h : Relation D d) (u : lowPart J 2) :
    d u = 0 := by
  by_contra hu
  let s := univ.filter (fun i => d i ≠ 0)
  obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun i => i.val.prime.val)
    (show s.Nonempty from ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
  have hd := (mem_filter.mp hi).2
  have hn : i.val.h ≠ 1 := fun he => hd (H.half_zero A h i he)
  let q := i.val.prime
  have hr : D.removePrime q (total D q) ≠ 0 := by
    rw [total_eq]
    exact rational_ne D q (H.second i hn).ne'
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hr
  have ht := h (D.gauge q) f
  rw [sum_eq_single i] at ht
  · rw [raw, ite_eq_right hn, wedge_prime] at ht
    exact mul_ne_zero hd hf ht
  · intro j _ hj
    by_cases h0 : d j = 0
    · rw [h0, zero_mul]
    have hle : j.val.prime.val ≤ q.val := hmax j (mem_filter.mpr ⟨mem_univ _, h0⟩)
    have hh : j.val.h ≠ 1 := fun he => h0 (H.half_zero A h j he)
    have hp : q ≠ j.val.prime := fun he => hj (H.ext j i he.symm
      ((((j.val.boundary_h (low j).1).resolve_left hh)).trans
        ((i.val.boundary_h (low i).1).resolve_left hn).symm))
    rw [raw, ite_eq_right hh, wedge_apply, D.gauge_prime, ite_eq_right hp,
      upper_triangular D _ _ hle, zero_mul, zero_mul, sub_zero, mul_zero]
  · simp

include H in
/-- Full column rank of the actual normalized second-order matrix on the table. -/
theorem rank_two (A : Quadratic D) (E : D.Exterior W) :
    LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let d := fun j : lowPart J 2 => (c j : ℂ) * coefficient j.val
  have ht : Relation D d := H.determinants E c hc
  have hz := H.relation_zero A ht i
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_right (coefficient_ne i.val))

end Table

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
