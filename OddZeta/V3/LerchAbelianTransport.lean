module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport and triangle inequalities of the genuine finite valuations · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


namespace Place

variable (r : Place)

/-- Pullback along a Galois automorphism does not change the rational prime. -/
def pull (σ : Gamma) : Place where
  p := r.p
  A := r.A.comap σ.toRingHom
  above := by
    have hn : (r.p.val : AlgNumbers) ≠ 0 := Nat.cast_ne_zero.mpr r.p.property.ne_zero
    rw [Valuation.val_lt_one_iff _ hn,← not_le,ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap,map_inv₀,map_natCast,← r.A.valuation_le_one_iff,not_le]
    exact (r.A.valuation.val_lt_one_iff hn).mp r.above

/-- Equality of two valuations is membership of both quotients in the
valuation ring. This characterization is independent of the value group. -/
theorem same (r : Place) {x y : AlgNumbers} (hx : x ≠ 0) (hy : y ≠ 0) :
    r.A.valuation x = r.A.valuation y ↔ x / y ∈ r.A ∧ y / x ∈ r.A := by
  have ha : 0 < r.A.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hb : 0 < r.A.valuation y := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hy)
  rw [← r.A.valuation_le_one_iff,← r.A.valuation_le_one_iff,
    map_div₀,map_div₀,div_le_one₀ hb,div_le_one₀ ha,le_antisymm_iff]

/-- The pullback preserves the rational scale, including at ramified primes. -/
theorem ord_pull (σ : Gamma) {x : AlgNumbers} (hx : x ≠ 0) :
    (r.pull σ).ord x = r.ord (σ x) := by
  have hp : (r.p.val : AlgNumbers) ≠ 0 := Nat.cast_ne_zero.mpr r.p.property.ne_zero
  have hσ := (map_ne_zero σ).mpr hx
  obtain ⟨n,a,hn,ha,hq⟩ := r.spec hσ
  rw [hq]
  apply (r.pull σ).ord_eq hx hn
  unfold base at ha ⊢
  rw [← map_pow,← map_zpow₀,r.same (pow_ne_zero n hσ) (zpow_ne_zero a hp)] at ha
  change (r.pull σ).A.valuation x ^ n = (r.pull σ).A.valuation (r.p.val : AlgNumbers) ^ a
  rw [← map_pow,← map_zpow₀,(r.pull σ).same (pow_ne_zero n hx) (zpow_ne_zero a hp)]
  simp only [pull,ValuationSubring.mem_comap,map_div₀,map_pow,map_zpow₀,map_natCast]
  exact ha

/-- The additive normalization reverses the multiplicative order. -/
theorem ord_anti {x y : AlgNumbers} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : r.A.valuation x ≤ r.A.valuation y) : r.ord y ≤ r.ord x := by
  obtain ⟨m,a,hm,ha,hx'⟩ := r.spec hx
  obtain ⟨n,b,hn,hb,hy'⟩ := r.spec hy
  have ht : r.base ^ (a * n) ≤ r.base ^ (b * m) := by
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← ha,← hb,← pow_mul,← pow_mul,
      Nat.mul_comm n m]
    exact pow_le_pow_left₀ zero_le he _
  have hu := (zpow_le_zpow_iff_right_of_lt_one₀ r.base_pos r.above).mp ht
  rw [hx',hy',div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hu

/-- The ultrametric inequality for the normalized rational orders. -/
theorem ord_triangle {x y : AlgNumbers} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    min (r.ord x) (r.ord y) ≤ r.ord (x-y) := by
  have ht := r.A.valuation.map_sub x y
  rcases max_choice (r.A.valuation x) (r.A.valuation y) with h|h
  · exact min_le_of_left_le (r.ord_anti (sub_ne_zero.mpr hxy) hx (ht.trans_eq h))
  · exact min_le_of_right_le (r.ord_anti (sub_ne_zero.mpr hxy) hy (ht.trans_eq h))

end Place

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
