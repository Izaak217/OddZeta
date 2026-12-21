module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative degree of ordinary Gamma values at all rational nonpoles · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Arguments


open Beta

variable {N : ℕ} [NeZero N] {J : Type} [Fintype J]
  {B : IntermediateField ℚ ℂ}

/-- A single original coordinate considered as a Laurent monomial. -/
def coordinate (i j : J) : ℤ := if i = j then 1 else 0

/-- Recovering the ordinary Gamma values from singleton exponents. -/
theorem value_coordinate (x : J → ℚ) :
    value x ∘ coordinate = (fun i ↦ Complex.Gamma (x i : ℂ)) := by
  funext i
  change ∏ j, Complex.Gamma (x j : ℂ) ^ coordinate i j = _
  rw [prod_eq_single i]
  · simp [coordinate]
  · exact fun j _ hj ↦ by simp [coordinate,Ne.symm hj]
  · simp

/-- The ordinary columns coincide with the monomial symbols of the singletons. -/
theorem weight_coordinate (hn : 2 ≤ N) (x : J → ℚ) (h : ∀ j, (x j).den ∣ N) :
    weights hn x h ∘ coordinate = (fun i ↦ symbol hn (x i) (h i)) := by
  funext i
  rw [Function.comp_apply,weights,sum_eq_single i]
  · simp [coordinate]
  · exact fun j _ hj ↦ by simp [coordinate,Ne.symm hj]
  · simp

/-- Unconditional relative upper bound for a finite list of rational Gamma
values with nonpositive integers excluded. -/
theorem values_le (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j)) (h : ∀ j, (x j).den ∣ N) :
    Algebra.trdeg B (generated B (fun i ↦ Complex.Gamma (x i : ℂ))) ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range
        (fun i ↦ symbol hn (x i) (h i)))) : Cardinal) := by
  rw [← value_coordinate,← weight_coordinate]
  exact degree_le hn hp x hx h coordinate

/-- Exact relative degree of the finite list, conditional on the common-level
comparison and arithmetic package. -/
theorem values (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (ha : GammaToric.Available B N)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j)) (h : ∀ j, (x j).den ∣ N) :
    Algebra.trdeg B (generated B (fun i ↦ Complex.Gamma (x i : ℂ))) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range
        (fun i ↦ symbol hn (x i) (h i)))) : Cardinal) := by
  rw [← value_coordinate,← weight_coordinate]
  exact degree hn hp ha x hx h coordinate

/-- Exact independence criterion with the original rational arguments,
including positive integers and half-integers. -/
theorem values_iff (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (ha : GammaToric.Available B N)
    (x : J → ℚ) (hx : ∀ j, Nonpole (x j)) (h : ∀ j, (x j).den ∣ N) :
    AlgebraicIndependent B (fun i ↦ Complex.Gamma (x i : ℂ)) ↔
      LinearIndependent ℚ (fun i ↦ symbol hn (x i) (h i)) := by
  rw [← value_coordinate,← weight_coordinate]
  exact independent_iff hn hp ha x hx h coordinate

end Arguments

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
