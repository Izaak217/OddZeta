module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # OddZeta.V3.LegendreQuinticResidue · v3.0.4

Elementary reduction at two for the polynomial of Example 8.5.
The cube of Frobenius fixes exactly the cubic part of the reduction.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Quintic

open Polynomial Equiv

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CharP B 2]

/-- Two distinct integral roots have distinct reductions in characteristic two.
Cancelling the difference before reducing would otherwise force the image
to be a simultaneous root of the polynomial and its derivative. -/
theorem reduce_injective (f : A →+* B) {x y : A} (hx : x^5 - x - 1 = 0)
    (hy : y^5 - y - 1 = 0) (h : f x = f y) : x = y := by
  by_contra hne
  have hprod : (x-y)*(x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4 - 1) = 0 := by
    linear_combination hx - hy
  have he := congrArg f ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
  have hp := congrArg f hy
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, h] at he hp
  have h2 := CharTwo.two_eq_zero (R := B)
  apply one_ne_zero (α := B)
  linear_combination f y * he - hp - 2 * (f y)^5 * h2

omit [CharP B 2] in
/-- In the reduction, the fixed points of the eighth-power map are precisely
the roots of the cubic factor. -/
theorem eighth_fixed {x : B} (hx : x^5 - x - 1 = 0) :
    x^8 = x ↔ x^3 + x^2 - 1 = 0 := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hx
  have he : x^8 - x = x*(x^3 + x^2 - 1) := by
    linear_combination x^3 * hx
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hn]

/-- The other factor is quadratic in characteristic two. -/
theorem eighth_moved {x : B} (hx : x^5 - x - 1 = 0) (hne : x^8 ≠ x) :
    x^2 - x + 1 = 0 := by
  have hprod : (x^2 - x + 1)*(x^3 + x^2 - 1) = 0 := by
    linear_combination hx + x * (CharTwo.two_eq_zero (R := B))
  exact (mul_eq_zero.mp hprod).resolve_right (mt (eighth_fixed hx).mpr hne)

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [CharP B 2] [Fintype T] [DecidableEq T] in
private theorem count_images {f : T → B} (hf : Function.Injective f) (s : Finset T)
    (p : B[X]) {n : ℕ} (hd : p.natDegree = n) (hn : 0 < n)
    (h : ∀ i ∈ s, p.eval (f i) = 0) : s.card ≤ n := by
  classical
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (hn.trans_eq hd.symm)
  rw [← Finset.card_image_of_injective s hf, ← hd]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact (mem_roots hp).mpr (h i hi)

/-- For the five distinct reduced roots, a permutation acting by eighth
powers has support of size two. -/
theorem eighth_isSwap (hc : Fintype.card T = 5) (σ : Perm T) (f : T → B)
    (hf : Function.Injective f) (hp : ∀ i, (f i)^5 - f i - 1 = 0)
    (ha : ∀ i, f (σ i) = (f i)^8) : σ.IsSwap := by
  have hne : σ ≠ 1 := by
    intro hs
    have hd : (X^3 + X^2 - 1 : B[X]).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
      · rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
        simp
    have h := count_images hf Finset.univ _ hd (by decide) fun i _ ↦ by
      simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
      exact (eighth_fixed (hp i)).mp (by simpa [hs] using (ha i).symm)
    rw [Finset.card_univ, hc] at h
    exact absurd h (by decide)
  have hd : (X^2 - X + 1 : B[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow_sub_X (by decide)]
    rw [natDegree_X_pow_sub_X (by decide)]
    simp
  apply Perm.card_support_eq_two.mp
  refine le_antisymm (count_images hf σ.support _ hd (by decide) ?_)
    (Perm.two_le_card_support_of_ne_one hne)
  intro i hi
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
  exact eighth_moved (hp i) fun he ↦ Perm.mem_support.mp hi (hf ((ha i).trans he))

end OddZeta.V3.Legendre.Quintic

#lint+ docBlameThm
