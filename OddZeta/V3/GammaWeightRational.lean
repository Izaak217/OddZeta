module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightRationalUpper
public import OddZeta.V3.GammaToricMonomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative degree of rational Gamma monomials · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Arguments


open Beta

variable {N : ℕ} [NeZero N] {J I : Type} [Fintype J] [Fintype I]
  {B : IntermediateField ℚ ℂ}

/-- Relative degree at arbitrary rational nonpoles. The lower bound uses
the compatible Fermat presentation at the chosen common level. -/
theorem degree (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (ha : GammaToric.Available B N)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : I → J → ℤ) :
    Algebra.trdeg B (generated B (value x ∘ e)) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (weights hn x h ∘ e))) : Cardinal) := by
  rw [generated_eq B hn x hx h e,rows_eq]
  exact GammaToric.degree_monomial hn hp ha _ _

/-- A finite list of Laurent monomials on any rational nonpoles is independent
precisely when its signed odd symbols are independent. -/
theorem independent_iff (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (ha : GammaToric.Available B N)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : I → J → ℤ) :
    AlgebraicIndependent B (value x ∘ e) ↔ LinearIndependent ℚ (weights hn x h ∘ e) := by
  rw [independent_iff_trdeg,degree hn hp ha x hx h e,Cardinal.mk_fintype,
    linearIndependent_iff_card_eq_finrank_span,Set.finrank]
  exact ⟨fun h ↦ (Nat.cast_injective h).symm,fun h ↦ congrArg Nat.cast h.symm⟩

/-- Equivalent real-valued statement for the usual real Gamma function
at rational nonpoles. -/
theorem degree_real (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (ha : GammaToric.Available B N)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : I → J → ℤ) :
    Algebra.trdeg B (generated B (fun i ↦
      ((∏ j, Real.Gamma (x j : ℝ) ^ e i j : ℝ) : ℂ))) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (weights hn x h ∘ e))) : Cardinal) := by
  have he : (fun i ↦ ((∏ j, Real.Gamma (x j : ℝ) ^ e i j : ℝ) : ℂ)) = value x ∘ e := by
    funext i
    rw [Complex.ofReal_prod,Function.comp_apply,value]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_zpow,← Complex.Gamma_ofReal,Complex.ofReal_ratCast]
  rw [he]
  exact degree hn hp ha x hx h e

end Arguments

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
