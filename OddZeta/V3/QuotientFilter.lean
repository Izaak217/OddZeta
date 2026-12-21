module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientPairing
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientFilter · v3.0.0

A finite window is indexed in reverse order by W. Its forward shift polynomial
is W.reverse. This convention lets us compute with X^h, even in the nonsplit
coefficient ring, and yields the exact annihilator criterion on all numerators.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F] {D : F[X]}

/-- Linearity of the residual observation at any one position. -/
def residualLinear (D : F[X]) (n : ℕ) : F[X] →ₗ[F] F where
  toFun P := residual D P n
  map_add' P Q := by
    rw [residual, residual, residual, add_modByMonic, origin, origin, origin,
      Polynomial.coe_add, add_mul, map_add, neg_add]
  map_smul' a P := by
    simp only [RingHom.id_apply, residual, smul_modByMonic, origin, Polynomial.coe_smul,
      smul_mul_assoc, map_smul, smul_neg]

/-- Consecutive observations in a progression, starting at b, with reversed weights. -/
def window (W : F[X]) (x : ℕ → F) (b h : ℕ) : F :=
  ∑ i ∈ range (W.natDegree + 1), W.coeff i * x (b + (W.natDegree - i) * h)

/-- In the ordinary forward shift convention the coefficients are those of W.reverse. -/
theorem window_forward (W : F[X]) (x : ℕ → F) (b h : ℕ) :
    window W x b h =
      ∑ j ∈ range (W.natDegree + 1), W.reverse.coeff j * x (b + j * h) := by
  unfold window
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [coeff_reverse, revAt_le hi', Nat.add_sub_cancel, Nat.sub_sub_self hi']

/-- The constant channel is multiplied by the value of the weight polynomial at one. -/
theorem window_const (W : F[X]) (a : F) (b h : ℕ) :
    window W (fun _ => a) b h = W.eval 1 * a := by
  rw [window, ← sum_mul, eval_eq_sum_range]
  simp

/-- Window addition for any two observation sequences. -/
theorem window_add (W : F[X]) (x y : ℕ → F) (b h : ℕ) :
    window W (fun j => x j + y j) b h = window W x b h + window W y b h := by
  simp only [window, mul_add, sum_add_distrib]

/-- Filtering a residual sequence amounts to multiplication by W(X^h) in the
original coefficient ring, read at the last index of the window. -/
theorem window_residual (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (W P : F[X]) (b h : ℕ) :
    window W (residual D P) b h =
      residual D (W.comp (X ^ h) * P) (b + W.natDegree * h) := by
  change _ = residualLinear D (b + W.natDegree * h) (W.comp (X ^ h) * P)
  rw [window, comp, eval₂_eq_sum_range, sum_mul, map_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mul_assoc, C_mul', map_smul, smul_eq_mul, ← pow_mul, Nat.mul_comm h i]
  have he : b + W.natDegree * h = b + (W.natDegree - i) * h + i * h := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hi']
  rw [he]
  exact congrArg (W.coeff i * ·) (residual_delay hD h0 hd P _ _).symm

/-- Exact annihilation criterion. The quantifier covers every numerator class,
not just one selected input series. No coprimality assumption on the step is used. -/
theorem annihilator_iff (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (W : F[X]) (b h : ℕ) :
    (∀ P : F[X], window W (residual D P) b h = 0) ↔ D ∣ W.comp (X ^ h) := by
  simp only [window_residual hD h0 hd]
  exact residual_separates hD h0 hd _ _

variable {ι : Type*}

/-- The interior divisor on the full shift grid. -/
def grid (S : Finset ι) (r d : ι → ℕ) (c : ι → F) : F[X] :=
  ∏ i ∈ S, (X ^ r i - C (c i)) ^ d i

/-- The backward polynomial of the filter. Its forward polynomial is the product
of the sparse factors in equation (5) of the shift windows note. -/
def gridWeights (S : Finset ι) (r d : ι → ℕ) (c : ι → F) (h : ℕ) : F[X] :=
  grid S r d (fun i => c i ^ h)

/-- A grid with positive orbit lengths is monic. -/
theorem grid_monic {S : Finset ι} {r : ι → ℕ} (hr : ∀ i ∈ S, 0 < r i)
    (d : ι → ℕ) (c : ι → F) : (grid S r d c).Monic :=
  monic_prod_of_monic _ _ fun i hi => (monic_X_pow_sub_C _ (hr i hi).ne').pow _

/-- The grid has the expected dimension, counting multiplicities. -/
theorem grid_degree {S : Finset ι} {r : ι → ℕ} (hr : ∀ i ∈ S, 0 < r i)
    (d : ι → ℕ) (c : ι → F) : (grid S r d c).natDegree = ∑ i ∈ S, r i * d i := by
  unfold grid
  rw [natDegree_prod_of_monic S (fun i => (X ^ r i - C (c i)) ^ d i)
    (fun i hi => (monic_X_pow_sub_C _ (hr i hi).ne').pow _)]
  apply sum_congr rfl
  intro i _
  rw [natDegree_pow, natDegree_X_pow_sub_C, Nat.mul_comm]

/-- The grid denominator is invertible at the origin for nonzero damping parameters. -/
theorem grid_nonzero {S : Finset ι} {r : ι → ℕ} {c : ι → F} (hr : ∀ i ∈ S, 0 < r i)
    (hc : ∀ i ∈ S, c i ≠ 0) (d : ι → ℕ) : (grid S r d c).coeff 0 ≠ 0 := by
  rw [grid, Polynomial.coeff_zero_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_pow, eval_X, zero_pow (hr i hi).ne', eval_C]
  exact pow_ne_zero _ (by simpa using hc i hi)

/-- Reversal is multiplicative over a field, including at zero. -/
def reverseHom (F : Type*) [Field F] : F[X] →* F[X] where
  toFun := reverse
  map_one' := by simpa only [C_1] using reverse_C (1 : F)
  map_mul' := reverse_mul_of_domain

/-- Explicit forward filter, including all gaps between its shift coefficients. -/
theorem grid_forward (S : Finset ι) (r d : ι → ℕ) (c : ι → F) (h : ℕ) :
    (gridWeights S r d c h).reverse =
      ∏ i ∈ S, (1 - C (c i ^ h) * X ^ r i) ^ d i := by
  change reverseHom F (∏ i ∈ S, (X ^ r i - C (c i ^ h)) ^ d i) = _
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_pow]
  change ((X ^ r i - C (c i ^ h)).reverse) ^ d i = _
  rw [reverse, natDegree_X_pow_sub_C, reflect_sub, reflect_monomial, reflect_C,
    revAt_le le_rfl, Nat.sub_self, pow_zero]

/-- Filter order is the interior dimension d, independent of the progression step. -/
theorem grid_order {S : Finset ι} {r : ι → ℕ} (hr : ∀ i ∈ S, 0 < r i)
    (d : ι → ℕ) (c : ι → F) (h : ℕ) :
    (gridWeights S r d c h).natDegree = ∑ i ∈ S, r i * d i :=
  grid_degree hr d _

/-- Polynomial certificate of the grid filter. The geometric difference identity
works orbit by orbit, so even coincident transformed orbits pose no problem here. -/
theorem grid_divides (S : Finset ι) (r d : ι → ℕ) (c : ι → F) (h : ℕ) :
    grid S r d c ∣ (gridWeights S r d c h).comp (X ^ h) := by
  rw [gridWeights, grid, grid, Polynomial.prod_comp]
  apply prod_dvd_prod_of_dvd
  intro i _
  rw [pow_comp, sub_comp, X_pow_comp, C_comp, ← pow_mul, Nat.mul_comm, pow_mul, map_pow]
  exact pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow _ _ h) _

/-- Complete cancellation of every interior residual sequence, at every origin.
The stated dimension positivity excludes the empty effective grid. -/
theorem grid_annihilates {S : Finset ι} {r d : ι → ℕ} {c : ι → F} (hr : ∀ i ∈ S, 0 < r i)
    (hc : ∀ i ∈ S, c i ≠ 0) (hd : 0 < ∑ i ∈ S, r i * d i) (b h : ℕ) (P : F[X]) :
    window (gridWeights S r d c h) (residual (grid S r d c) P) b h = 0 :=
  (annihilator_iff (grid_monic hr d c) (grid_nonzero hr hc d)
    (by rwa [grid_degree hr]) _ b h).mpr (grid_divides S r d c h) P

end OddZeta.V3.Quotient

#lint+ docBlameThm
