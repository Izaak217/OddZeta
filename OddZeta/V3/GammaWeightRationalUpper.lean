module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightLaurent
public import OddZeta.V3.BetaMotionRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional upper bounds for rational Gamma arguments · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Arguments


open Beta

variable {N : ℕ} [NeZero N] {J I : Type} [Fintype J]
  {B : IntermediateField ℚ ℂ}

/-- Recurrence at each nonpole preserves the actual field of any finite
monomial list. The base field here need not contain pi. -/
theorem generated_eq (B : IntermediateField ℚ ℂ) (hn : 2 ≤ N)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : I → J → ℤ) :
    generated B (value x ∘ e) =
      generated B (monomial (labels hn x h) ∘ (row x ∘ e)) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨i,rfl⟩
    obtain ⟨c,_,he⟩ := value_eq hn x hx h (e i)
    rw [Function.comp_apply,he]
    exact IntermediateField.mul_mem _ (SubfieldClass.ratCast_mem _ _)
      (IntermediateField.subset_adjoin B _ ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc,he⟩ := value_eq hn x hx h (e i)
    have ht : value x (e i) ∈ generated B (value x ∘ e) :=
      IntermediateField.subset_adjoin B _ ⟨i,rfl⟩
    have hv := IntermediateField.mul_mem _ (SubfieldClass.ratCast_mem _ c⁻¹) ht
    rw [he,Rat.cast_inv,inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hc)] at hv
    exact hv

/-- All rows of the reduced expression have their prescribed rational symbols. -/
theorem rows_eq (hn : 2 ≤ N) (x : J → ℚ) (h : ∀ j, (x j).den ∣ N) (e : I → J → ℤ) :
    weights hn x h ∘ e = monomialWeight (labels hn x h) ∘ (row x ∘ e) :=
  funext fun i ↦ weight_eq hn x h (e i)

variable [Fintype I]

/-- For arbitrary rational nonpoles the upper bound only uses the hypothesis
that pi belongs to the coefficient field. -/
theorem degree_le (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : I → J → ℤ) :
    Algebra.trdeg B (generated B (value x ∘ e)) ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (weights hn x h ∘ e))) : Cardinal) := by
  rw [generated_eq B hn x hx h e,rows_eq]
  exact monomial_trdeg_le B hp _ _

end Arguments

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
