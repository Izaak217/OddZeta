module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientExtremes
public import OddZeta.V3.QuotientModes
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientDamping · v3.0.0

The largest and the smallest exponential bases of the forward
filter arise at the empty and full subsets respectively. This
requires no separation of its other coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℚ}

/-- Rational exponential base for a subset of the individual factors. -/
def damping (x : ι → ℚ) (S : Finset ι) : ℚ := ∏ i ∈ S, x i

omit [Fintype ι] [DecidableEq ι] in
/-- Every exponential base is strictly positive. -/
theorem positive (hx : ∀ i, 0 < x i) (S : Finset ι) : 0 < damping x S :=
  prod_pos (fun i _ => hx i)

omit [Fintype ι] in
/-- Adding at least one factor strictly decreases the exponential base. -/
theorem decrease (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    {S T : Finset ι} (hst : S ⊆ T) (hne : S ≠ T) :
    damping x T < damping x S := by
  obtain ⟨i,hi,hni⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst,hne⟩)
  have hp : ∏ i ∈ T \ S, x i < 1 := by
    have him := mem_sdiff.mpr ⟨hi,hni⟩
    rw [← mul_prod_erase _ x him]
    have hle : ∏ j ∈ (T \ S).erase i, x j ≤ 1 := by
      simpa using prod_le_prod₀ (s := (T \ S).erase i)
        (fun j _ => (hx j).le) (fun j _ => (hx' j).le)
    exact ((mul_le_mul_of_nonneg_left hle (hx i).le).trans (mul_one (x i)).le).trans_lt (hx' i)
  rw [damping, ← prod_sdiff hst]
  exact mul_lt_of_lt_one_left (positive hx S) hp

/-- The forward filter is the sum over subsets of factors. -/
theorem expansion (x : ι → ℚ) (r : ι → ℕ) (h : ℕ) :
    product r (fun i => (x i : ℂ)^h) =
      ∑ S : Finset ι, C ((damping x S : ℂ)^h * (-1)^S.card) * X^(∑ i ∈ S, r i) := by
  rw [product, prod_sub (fun _ => (1:ℂ[X])) (fun i => C ((x i : ℂ)^h) * X^r i)]
  have he : (univ : Finset ι).powerset = univ := by ext S; simp
  rw [he]
  apply sum_congr rfl
  intro S _
  rw [prod_const_one, mul_one, prod_mul_distrib, ← map_prod, prod_pow,
    prod_pow_eq_pow_sum, damping, Rat.cast_prod, map_mul, map_pow, map_pow, map_neg, map_one]
  ring


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
