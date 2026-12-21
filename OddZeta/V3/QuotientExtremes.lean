module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSeparation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientExtremes · v3.0.0

Extremal coefficients of moving determinants. Rational exponential
separation works even when different products have the same base.
Only the smallest and the largest positive bases will be used.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {h : ℕ → ℕ}

/-- Products of complex scalar sequences preserve rational polynomial dependence. -/
theorem moving_mul {f g : ℕ → ℂ} (hf : Moving h f) (hg : Moving h g) :
    Moving h (fun n => f n * g n) := by
  induction hf with
  | @term u hu x =>
    induction hg with
    | @term v hv y =>
      convert Moving.term (hu.mul hv) (x*y) using 1
      funext n
      simp only [Rat.smul_def, Rat.cast_mul]
      ring
    | add _ _ ih₁ ih₂ => simpa only [mul_add] using ih₁.add ih₂
  | add _ _ ih₁ ih₂ => simpa only [add_mul] using ih₁.add ih₂

omit [Fintype J] in
/-- Finite products of admissible scalar sequences are admissible. -/
theorem moving_prod (S : Finset J) (f : J → ℕ → ℂ) (hf : ∀ j, Moving h (f j)) :
    Moving h (fun n => ∏ j ∈ S, f j n) := by
  induction S using Finset.induction_on with
  | empty => simpa using Moving.const h (1 : ℂ)
  | @insert j S hj ih =>
    simpa only [prod_insert hj] using moving_mul (hf j) ih

/-- A determinant is admissible whenever all of its entries are. -/
theorem moving_det (A : ℕ → Matrix J J ℂ)
    (ha : ∀ i j, Moving h (fun n => A n i j)) : Moving h (fun n => (A n).det) := by
  simp only [Matrix.det_apply']
  exact Moving.sum univ _ (fun σ _ => moving_mul (Moving.const _ _)
    (moving_prod univ _ (fun j => ha (σ j) j)))

/-- Select one matrix per column. -/
def columns (A : ι → Matrix J J ℂ) (f : J → ι) : Matrix J J ℂ :=
  Matrix.of fun i j => A (f j) i j

/-- An exponential combination of finitely many matrices. -/
def combine (x : ι → ℚ) (A : ι → Matrix J J ℂ) (n : ℕ) : Matrix J J ℂ :=
  Matrix.of fun i j => ∑ k, (x k : ℂ)^n * A k i j

/-- Multilinear expansion, with no assumption on coincidences of bases. -/
theorem expand (x : ι → ℚ) (A : ι → Matrix J J ℂ) (n : ℕ) :
    (combine x A n).det = ∑ f : J → ι, (∏ j, x (f j))^n • (columns A f).det := by
  classical
  simp only [Matrix.det_apply', combine, columns, Matrix.of_apply, Rat.smul_def,
    Rat.cast_pow, Rat.cast_prod, mul_sum]
  rw [sum_comm (s := (univ : Finset (J → ι)))]
  apply sum_congr rfl
  intro σ _
  rw [Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib, ← prod_pow]
  ring

/-- Equality of products of positive numbers forces equality in
every factor under the same monotonicity assumption. -/
theorem equality {a b : J → ℚ} (ha : ∀ j, 0 < a j) (hb : ∀ j, a j ≤ b j)
    (he : ∏ j, a j = ∏ j, b j) (j : J) : a j = b j := by
  by_contra hne
  have ht := lt_of_le_of_ne (hb j) hne
  rw [← mul_prod_erase _ a (mem_univ j), ← mul_prod_erase _ b (mem_univ j)] at he
  apply he.not_lt
  exact (mul_lt_mul_of_pos_right ht
    (prod_pos (s := univ.erase j) (fun i _ => ha i))).trans_le
      (mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (s := univ.erase j) (fun i _ => (ha i).le) (fun i _ => hb i))
        ((ha j).trans ht).le)

/-- Vanishing of the full determinant forces vanishing of the matrix
belonging to a unique smallest or largest exponential base. -/
theorem extreme (hh : Tendsto h atTop atTop) {x : ι → ℚ} (hx : ∀ i, 0 < x i)
    (A : ι → ℕ → Matrix J J ℂ) (ha : ∀ k i j, Moving h (fun n => A k n i j))
    (he : ∀ n, (combine x (fun k => A k n) (h n)).det = 0)
    (k : ι) (hk : ∀ i, x i = x k → i = k)
    (hm : (∀ i, x i ≤ x k) ∨ (∀ i, x k ≤ x i)) :
    ∀ᶠ n in atTop, (A k n).det = 0 := by
  classical
  let b := fun f : J → ι => ∏ j, x (f j)
  let t : J → ι := fun _ => k
  have heq (f : J → ι) (hf : b f = b t) : f = t := by
    funext j
    apply hk
    rcases hm with hm|hm
    · exact equality (fun i => hx (f i)) (fun i => hm (f i)) hf j
    exact (equality (fun _ => hx k) (fun i => hm (f i)) hf.symm j).symm
  let y := fun f n => (columns (fun k => A k n) f).det
  have ht : ∀ᶠ n in atTop, (∑ f, b f ^ h n • y f n) ∈ (⊥ : Submodule ℚ ℂ) := by
    filter_upwards with n
    rw [Submodule.mem_bot]
    exact (expand x (fun k => A k n) (h n)).symm.trans (he n)
  have hs := separate_mod univ hh b (fun f _ => prod_pos (fun j _ => hx (f j))) y
    (fun f _ => moving_det _ (fun i j => ha (f j) i j)) _ ht
  filter_upwards [hs] with n hn
  have hp := hn (b t) (mem_image_of_mem b (mem_univ t))
  have htm : t ∈ univ.filter (fun f => b f = b t) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [Submodule.mem_bot, sum_eq_single_of_mem t htm] at hp
  · exact hp
  intro f hf hne
  exact (hne (heq f (mem_filter.mp hf).2)).elim


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
