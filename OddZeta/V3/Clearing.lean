module

import Batteries.Tactic.Lint
public import OddZeta.V3.RelativeMotion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring

/-! # Clearing the entire old period field on finite lists · v3.0.0

The generating family may be infinite and arbitrarily dependent. Zero
coefficients use denominator one, even if a supplied fraction is 0/0.
-/

@[expose] public section

namespace OddZeta.V3.Symbols

open MvPolynomial

variable {F δ ι : Type} [Field F] [Algebra F ℂ] {old : δ → ℂ}

/-- Uniform polynomial identities with a regular denominator from the old
generators. All new points are allowed in the identity. -/
theorem clear_coefficients
    (h : ∀ a : F, algebraMap F ℂ a ∈ IntermediateField.adjoin AlgNumbers (Set.range old))
    (p : MvPolynomial ι F) :
    ∃ (q : MvPolynomial (δ ⊕ ι) AlgNumbers) (d : MvPolynomial δ AlgNumbers),
      aeval old d ≠ 0 ∧ ∀ x : ι → ℂ,
      aeval (Sum.elim old x) q = aeval old d * aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    by_cases hz : algebraMap F ℂ a = 0
    · exact ⟨0, 1, by simp, fun x => by simp [hz]⟩
    obtain ⟨r, s, hs⟩ := (IntermediateField.mem_adjoin_range_iff AlgNumbers old _).mp (h a)
    have hn : aeval old s ≠ 0 := fun he => hz (by rw [hs, he, div_zero])
    refine ⟨rename Sum.inl r, s, hn, fun x => ?_⟩
    rw [aeval_rename, aeval_C, hs, mul_div_cancel₀ _ hn]
    rfl
  | add p t hp ht =>
    obtain ⟨q, d, hn, he⟩ := hp
    obtain ⟨q', d', hn', he'⟩ := ht
    refine ⟨q * rename Sum.inl d' + q' * rename Sum.inl d, d * d',
      by rw [map_mul]; exact mul_ne_zero hn hn', fun x => ?_⟩
    rw [map_add, map_mul, map_mul, aeval_rename, aeval_rename, he, he', map_add, map_mul]
    change aeval old d * aeval x p * aeval old d' + aeval old d' * aeval x t * aeval old d = _
    ring
  | mul_X p i hp =>
    obtain ⟨q, d, hn, he⟩ := hp
    refine ⟨q * X (Sum.inr i), d, hn, fun x => ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, he, mul_assoc]
    rfl

/-- Select precisely the old slots needed by the numerator. The denominator
is fixed at its nonzero numerical value. No rank assumption on old slots is made. -/
theorem finite_clear
    (h : ∀ a : F, algebraMap F ℂ a ∈ IntermediateField.adjoin AlgNumbers (Set.range old))
    (p : MvPolynomial ι F) :
    ∃ (s : Finset δ) (q : MvPolynomial (s ⊕ ι) AlgNumbers) (d : ℂ),
      d ≠ 0 ∧ ∀ x : ι → ℂ,
      aeval (Sum.elim (fun j : s => old j.val) x) q = d * aeval x p := by
  classical
  obtain ⟨q, d, hn, he⟩ := clear_coefficients h p
  let s := q.vars.toLeft
  let f : s ⊕ ι → δ ⊕ ι := Sum.map Subtype.val id
  have hf : Function.Injective f := Subtype.val_injective.sumMap Function.injective_id
  have hs : ↑q.vars ⊆ Set.range f := by
    rintro (j|i) hj
    · exact ⟨Sum.inl ⟨j, Finset.mem_toLeft.mpr hj⟩, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩
  obtain ⟨r, hr⟩ := exists_rename_eq_of_vars_subset_range q f hf hs
  refine ⟨s, r, aeval old d, hn, fun x => ?_⟩
  have hm : Sum.elim old x ∘ f = Sum.elim (fun j : s => old j.val) x := by
    funext j
    cases j <;> rfl
  rw [← hm, ← aeval_rename, hr, he]

end OddZeta.V3.Symbols

#lint+ docBlameThm
