module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEmbeddings
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual finite places and their Galois conjugates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {p : ℕ}

/-- Pull an additive normalized valuation back along a complex field embedding. -/
def pull (A : Adic p) (F : ℂ →+* ℂ) : Adic p where
  prime := A.prime
  odd := A.odd
  v x := A.v (F x)
  natural n hn := by rw [map_natCast, A.natural n hn]
  mul hx hy := by rw [map_mul, A.mul ((map_ne_zero F).mpr hx)
    ((map_ne_zero F).mpr hy)]
  sub hx hy hxy := by
    rw [map_sub]
    exact A.sub ((map_ne_zero F).mpr hx)
      ((map_ne_zero F).mpr hy) (F.injective.ne hxy)

/-- Galois-conjugating a finite place on the algebraic numbers gives another
normalized valuation on the same domain. -/
theorem conjugate_place (A : Adic p) (σ : Gamma) :
    ∃ B : Adic p, ∀ x : AlgNumbers, B.v x = A.v (σ x) := by
  obtain ⟨F,hF⟩ := extend_complex ((algebraMap AlgNumbers ℂ).comp σ.toRingHom)
  exact ⟨pull A F, fun x ↦ congrArg A.v (hF x)⟩

/-- Every odd rational prime admits a normalized additive valuation on ℂ. -/
theorem exists_adic (hp : p.Prime) (ho : Odd p) : Nonempty (Adic p) := by
  let : Fact p.Prime := ⟨hp⟩
  let g : AlgNumbers →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  obtain ⟨F,-⟩ := extend_complex g.toRingHom
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨⟨hp, ho, fun x ↦ -Real.log ‖F x‖ / Real.log p, ?_, ?_, ?_⟩⟩
  · intro n hn
    have hN := PadicComplex.norm_extends' p (n : ℚ_[p])
    change ‖algebraMap ℚ_[p] ℂ_[p] n‖ = _ at hN
    rw [map_natCast] at hN
    rw [map_natCast,hN,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
      Padic.valuation_natCast,Nat.multiplicity_eq_factorization hp,Real.log_zpow,
      Int.cast_neg,Int.cast_natCast,neg_mul,neg_neg,mul_div_cancel_right₀ _ hlog.ne']
  · intro x y hx hy
    rw [map_mul,norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero F).mpr hx))
      (norm_ne_zero_iff.mpr ((map_ne_zero F).mpr hy)), neg_add,add_div]
  · intro x y hx hy hxy
    rw [map_sub]
    have he := PadicComplex.isNonarchimedean p (F x) (-F y)
    rw [← sub_eq_add_neg, norm_neg] at he
    have hn : 0 < ‖F x - F y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (F.injective.ne hxy))
    rcases max_choice ‖F x‖ ‖F y‖ with h|h
    · exact min_le_of_left_le (div_le_div_of_nonneg_right
        (neg_le_neg (Real.log_le_log hn (he.trans_eq h))) hlog.le)
    · exact min_le_of_right_le (div_le_div_of_nonneg_right
        (neg_le_neg (Real.log_le_log hn (he.trans_eq h))) hlog.le)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
