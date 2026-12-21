module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianPlaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational orders on the algebraic closure · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


/-- Signs of rational integers have trivial valuation. -/
theorem absolute (A : ValuationSubring AlgNumbers) (z : ℤ) :
    A.valuation (z : AlgNumbers) = A.valuation (z.natAbs : AlgNumbers) := by
  rcases Int.natAbs_eq z with h|h <;> nth_rw 1 [h] <;> simp

namespace Place

variable (r : Place)

/-- The generator in the ordered group of this valuation. -/
def base : r.A.ValueGroup := r.A.valuation (r.p.val : AlgNumbers)

/-- The rational prime is nonzero in the global field. -/
theorem base_pos : 0 < r.base :=
  pos_iff_ne_zero.mpr ((map_ne_zero r.A.valuation).mpr (Nat.cast_ne_zero.mpr r.p.property.ne_zero))

/-- Every nonzero rational number has integral order. -/
theorem power_rat {q : ℚ} (hq : q ≠ 0) :
    ∃ m : ℤ, r.A.valuation (q : AlgNumbers) = r.base ^ m := by
  obtain ⟨a,ha⟩ := r.power_nat q.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
  obtain ⟨b,hb⟩ := r.power_nat q.den q.den_ne_zero
  refine ⟨(a : ℤ) - b,?_⟩
  rw [Rat.cast_def,map_div₀,absolute,ha,hb,zpow_sub₀ r.base_pos.ne',zpow_natCast,zpow_natCast]
  rfl

/-- Algebraic numbers have rational order, by the valuation equation
coming from a minimal polynomial. -/
theorem power {x : AlgNumbers} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ a : ℤ, 0 < n ∧ r.A.valuation x ^ n = r.base ^ a := by
  obtain ⟨n,q,hn,-,he⟩ :=
    r.A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)
  rw [eq_ratCast] at he
  have hq : q ≠ 0 := by
    intro e
    rw [e,Rat.cast_zero,map_zero] at he
    exact pow_ne_zero _ ((map_ne_zero r.A.valuation).mpr hx) he
  obtain ⟨a,ha⟩ := r.power_rat hq
  exact ⟨n,a,hn,he.trans ha⟩

/-- Rational normalization of the multiplicative value. -/
theorem exists_order (x : AlgNumbers) :
    ∃ q : ℚ, x ≠ 0 → ∃ n : ℕ, ∃ a : ℤ, 0 < n ∧
      r.A.valuation x ^ n = r.base ^ a ∧ q = a / (n : ℚ) := by
  by_cases hx : x = 0
  · exact ⟨0,fun h ↦ (h hx).elim⟩
  obtain ⟨n,a,hn,ha⟩ := r.power hx
  exact ⟨_,fun _ ↦ ⟨n,a,hn,ha,rfl⟩⟩

/-- Order at a place, scaled to take the value one at the residue characteristic. -/
def ord (x : AlgNumbers) : ℚ := (r.exists_order x).choose

/-- A usable power equation for the normalized order. -/
theorem spec {x : AlgNumbers} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ a : ℤ, 0 < n ∧ r.A.valuation x ^ n = r.base ^ a ∧ r.ord x = a / (n : ℚ) :=
  (r.exists_order x).choose_spec hx

/-- Uniqueness of the order computed from any power equation. -/
theorem ord_eq {x : AlgNumbers} (hx : x ≠ 0) {n : ℕ} {a : ℤ}
    (hn : 0 < n) (he : r.A.valuation x ^ n = r.base ^ a) :
    r.ord x = a / (n : ℚ) := by
  obtain ⟨m,b,hm,hb,hq⟩ := r.spec hx
  have ht : b * n = a * m := by
    apply zpow_right_injective₀ r.base_pos r.above.ne
    dsimp only
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← hb,← he,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hq,div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast ht

end Place

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
