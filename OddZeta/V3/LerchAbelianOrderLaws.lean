module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Additivity and normalization of the rational orders · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


namespace Place

variable (r : Place)

/-- The normalized order is additive under multiplication. -/
theorem ord_mul {x y : AlgNumbers} (hx : x ≠ 0) (hy : y ≠ 0) :
    r.ord (x*y) = r.ord x + r.ord y := by
  obtain ⟨m,a,hm,ha,hx'⟩ := r.spec hx
  obtain ⟨n,b,hn,hb,hy'⟩ := r.spec hy
  have he : r.A.valuation (x*y) ^ (m*n) = r.base ^ (a*n + b*m) := by
    rw [map_mul,mul_pow,pow_mul,ha, Nat.mul_comm m n,pow_mul,hb,
      zpow_add₀ r.base_pos.ne',zpow_mul,zpow_natCast,zpow_mul,zpow_natCast]
  rw [r.ord_eq (mul_ne_zero hx hy) (mul_pos hm hn) he,hx',hy']
  push_cast
  field_simp

/-- Vanishing of the order characterizes the local units. -/
theorem ord_zero_iff {x : AlgNumbers} (hx : x ≠ 0) :
    r.ord x = 0 ↔ r.A.valuation x = 1 := by
  constructor
  · intro he
    obtain ⟨n,a,hn,ha,h⟩ := r.spec hx
    rw [he,eq_comm,div_eq_zero_iff] at h
    have hz : a = 0 := Int.cast_eq_zero.mp (h.resolve_right (by positivity))
    rw [hz,zpow_zero] at ha
    exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp ha
  · intro he
    have hp : r.A.valuation x ^ 1 = r.base ^ (0 : ℤ) := by rw [he,one_pow,zpow_zero]
    simp [r.ord_eq hx one_pos hp]

/-- All places are normalized at every rational prime simultaneously. -/
theorem normalized (q : Nat.Primes) :
    r.ord (q.val : AlgNumbers) = if r.p = q then 1 else 0 := by
  split
  · next he =>
    subst q
    have hp : r.A.valuation (r.p.val : AlgNumbers) ^ 1 = r.base ^ (1 : ℤ) := by
      rw [pow_one,zpow_one]
      rfl
    simp [r.ord_eq (Nat.cast_ne_zero.mpr r.p.property.ne_zero) one_pos hp]
  · next he =>
    apply (r.ord_zero_iff (Nat.cast_ne_zero.mpr q.property.ne_zero)).mpr
    exact r.unit_nat (fun h ↦ he (Subtype.ext ((Nat.prime_dvd_prime_iff_eq
      r.p.property q.property).mp h)))

end Place

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
