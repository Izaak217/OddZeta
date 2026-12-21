module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightArguments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Laurent tables at arbitrary rational arguments · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Arguments


variable {N : ℕ} [NeZero N] {J : Type} [Fintype J]

/-- The Gamma Laurent product before removing integer shifts. -/
def value (x : J → ℚ) (e : J → ℤ) : ℂ := ∏ j, Complex.Gamma (x j : ℂ) ^ e j

/-- Common-level labels in the same order as the input arguments. -/
def labels (hn : 2 ≤ N) (x : J → ℚ) (h : ∀ j, (x j).den ∣ N) : J → Num N :=
  fun j ↦ label hn (x j) (h j)

/-- Integer columns are removed simultaneously from every exponent row. -/
def row (x : J → ℚ) (e : J → ℤ) : J → ℤ :=
  fun j ↦ trim (x j) (e j)

/-- The rational weight of a Laurent monomial, retaining zero columns. -/
def weights (hn : 2 ≤ N) (x : J → ℚ) (h : ∀ j, (x j).den ∣ N) (e : J → ℤ) :
    (ZMod N)ˣ → ℚ := ∑ j, (e j : ℚ) • symbol hn (x j) (h j)

/-- The symbol of the reduced expression is exactly the desired rational weight. -/
theorem weight_eq (hn : 2 ≤ N) (x : J → ℚ) (h : ∀ j, (x j).den ∣ N) (e : J → ℤ) :
    weights hn x h e = monomialWeight (labels hn x h) (row x e) := by
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hd : (x j).den = 1 <;> simp [symbol,labels,row,trim,hd]

/-- Recurrence at rational nonpoles removes exactly the signed integral
powers and retains a nonzero rational multiplier for each monomial. -/
theorem value_eq (hn : 2 ≤ N) (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : J → ℤ) :
    ∃ c : ℚ, c ≠ 0 ∧ value x e = (c : ℂ) * monomial (labels hn x h) (row x e) := by
  choose c hc he using fun j ↦ reduce_label hn (hx j) (h j)
  refine ⟨∏ j, c j ^ e j,prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hc j),?_⟩
  rw [value,monomial,Rat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [he,mul_zpow,Rat.cast_zpow,← zpow_mul]
  by_cases hd : (x j).den = 1 <;> simp [labels,row,trim,hd]

/-- The exact Tate power counts only the nonintegral arguments, with
multiplicities, even for arbitrary negative rational nonpoles. -/
theorem value_pi (hn : 2 ≤ N) (x : J → ℚ) (hx : ∀ j, Nonpole (x j))
    (h : ∀ j, (x j).den ∣ N) (e : J → ℤ) (he : weights hn x h e = 0) :
    ∃ c : ℂ, c ∈ AlgNumbers ∧ c ≠ 0 ∧
      value x e = c * (Real.sqrt Real.pi : ℂ) ^ (∑ j, row x e j) := by
  rw [weight_eq] at he
  obtain ⟨a,ha,hav⟩ := value_eq hn x hx h e
  obtain ⟨b,hb,hb',hbv⟩ := monomial_pi _ _ he
  exact ⟨(a : ℂ) * b,AlgNumbers.mul_mem (SubfieldClass.ratCast_mem _ _) hb,
    mul_ne_zero (Rat.cast_ne_zero.mpr ha) hb',by rw [hav,hbv,mul_assoc]⟩

end Arguments

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
