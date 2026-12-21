module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSigns · v3.0.0

An elementary finite proof of the sign-pattern lemma used for the
quadratic extensions. It requires no finiteness of the acting group.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre



open Finset

variable {I G K : Type*} [Mul G] [Field K]

/-- A finite linear combination of nontrivial multiplicative functions
cannot be a nonzero constant. Repetitions among the functions are allowed. -/
theorem constant_zero (f : I → G → K) (s : Finset I)
    (hm : ∀ i ∈ s, ∀ x y, f i (x*y) = f i x * f i y)
    (hn : ∀ i ∈ s, ∃ x, f i x ≠ 1)
    (a : I → K) (c : K) (he : ∀ x, c + ∑ i ∈ s, a i * f i x = 0)
    [Nonempty G] : c = 0 := by
  classical
  induction s using Finset.induction_on generalizing c a with
  | empty => simpa using he (Classical.arbitrary G)
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := hn i (mem_insert_self ..)
    have hc : c*(f i y-1) = 0 := by
      apply ih (fun j hj => hm j (mem_insert_of_mem hj))
        (fun j hj => hn j (mem_insert_of_mem hj)) (fun j => a j * (f i y-f j y))
      intro x
      have h₁ := he x
      have h₂ := he (x*y)
      rw [sum_insert hi] at h₁
      rw [sum_insert hi,hm i (mem_insert_self ..)] at h₂
      have hv : (∑ j ∈ s, a j * (f i y-f j y) * f j x) =
          f i y * (∑ j ∈ s, a j * f j x) - ∑ j ∈ s, a j * f j (x*y) := by
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [hm j (mem_insert_of_mem hj)]
        ring
      rw [hv]
      linear_combination f i y * h₁ - h₂
    exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hy)

/-- A family of signs with no trivial nonempty finite product realizes
every prescribed pattern on a finite set. The acting group may be infinite. -/
theorem all_signs [Nonempty G] (f : I → G → K) (s : Finset I)
    (hm : ∀ i, ∀ x y, f i (x*y) = f i x * f i y)
    (hf : ∀ i x, f i x = 1 ∨ f i x = -1)
    (hn : ∀ t ⊆ s, t.Nonempty → ∃ x, (∏ i ∈ t, f i x) ≠ 1)
    (w : I → K) (hw : ∀ i ∈ s, w i = 1 ∨ w i = -1) :
    ∃ x, ∀ i ∈ s, f i x = w i := by
  classical
  by_contra h
  push Not at h
  have hz (x : G) : ∏ i ∈ s, (1+w i*f i x) = 0 := by
    obtain ⟨i, hi, hne⟩ := h x
    apply prod_eq_zero hi
    rcases hf i x with he|he <;> rcases hw i hi with he'|he' <;>
      simp [he,he'] at hne ⊢
  apply (one_ne_zero : (1 : K) ≠ 0)
  apply constant_zero (fun t : Finset I => fun x => ∏ i ∈ t, f i x)
    (s.powerset.erase ∅) _ _ (fun t => ∏ i ∈ t, w i)
  · intro x
    have h₀ : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset _)
    specialize hz x
    rw [prod_one_add,← add_sum_erase _ _ h₀] at hz
    simpa only [prod_empty,prod_mul_distrib,mul_one] using hz
  · intro t _ x y
    simp_rw [hm,prod_mul_distrib]
  intro t ht
  exact hn t (mem_powerset.mp (mem_erase.mp ht).2)
    (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)


end OddZeta.V3.Legendre

#lint+ docBlameThm
