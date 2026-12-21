module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCoefficients
public import OddZeta.V3.Clearing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite tensor-product comparison before clearing the old field · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset MvPolynomial Symbols
open scoped Classical


variable {I T δ : Type} [Fintype I]

/-- A finite tensor presentation, prior to choosing polynomial coefficients.
Every monomial in the rectangular box is represented by one fixed algebraic
column on the initial and translated rows of the same reduced quotient. -/
structure Products (x : I → ℂ) (moved : T → I → ℂ) (n : ℕ) where
  /-- Arithmetic group after finite extension. -/
  H : Subgroup Gamma
  /-- Row comparison theory on that group. -/
  R : RowTheory H ℚ_[2]
  /-- The common reduced row. -/
  Q : ReducedRow R
  /-- The pure product columns. -/
  columns : Box I n → Q.ι → AlgNumbers
  /-- Translations of the distinguished row. -/
  translate : T → Q.ι → ℂ
  /-- Initial evaluation of each tensor product. -/
  initial : ∀ a, (∑ j, algebraMap AlgNumbers ℂ (columns a j) * Q.v j) =
    powerValue x (boxIndex n a)
  /-- The very same columns with every allowed row translation. -/
  translated : ∀ t a, (∑ j, algebraMap AlgNumbers ℂ (columns a j) * translate t j) =
    powerValue (moved t) (boxIndex n a)

namespace Products

variable {x : I → ℂ} {moved : T → I → ℂ} {n : ℕ}

/-- The fixed-line hypothesis concerns just the indicated reduced-row theory. -/
def Checked (x : I → ℂ) (moved : T → I → ℂ) (n : ℕ) : Prop :=
  ∃ B : Products x moved n, B.R.FixedLine

/-- The polynomial column built from the product columns, using no numerical
entries of the original row. -/
def combine (p : MvPolynomial I AlgNumbers) (B : Products x moved p.totalDegree) :
    B.Q.ι → AlgNumbers :=
  fun j => ∑ a, p.coeff (boxIndex _ a) * B.columns a j

/-- Linear evaluation of the polynomial column on any row that realizes all
the prescribed products. -/
theorem combine_eval (p : MvPolynomial I AlgNumbers) (B : Products x moved p.totalDegree)
    (v : B.Q.ι → ℂ) (z : I → ℂ)
    (hv : ∀ a, (∑ j, algebraMap AlgNumbers ℂ (B.columns a j) * v j) =
      powerValue z (boxIndex p.totalDegree a)) :
    (∑ j, algebraMap AlgNumbers ℂ (combine p B j) * v j) = aeval z p := by
  simp only [combine, map_sum, map_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hv]
  exact box_aeval p z

/-- A numerical vanishing forces the combined column to vanish in the quotient.
Consequently every translated row gives zero for that polynomial. -/
theorem Checked.propagate (p : MvPolynomial I AlgNumbers)
    (h : Checked x moved p.totalDegree) (hp : aeval x p = 0) :
    ∀ t, aeval (moved t) p = 0 := by
  obtain ⟨B, hB⟩ := h
  have hc := B.Q.column hB (combine p B) ((combine_eval p B _ _ B.initial).trans hp)
  intro t
  rw [← combine_eval p B _ _ (B.translated t), hc]
  simp

/-- Evaluate old and new coordinates on disjoint index sets. Only a finite
subset of the old family is needed for any one tensor construction. -/
def joint (old : δ → ℂ) (s : Finset δ) (z : I → ℂ) : s ⊕ I → ℂ :=
  Sum.elim (fun j : s => old j.val) z

/-- Finite tests may use different row theories, subgroups, tensor powers and
translations for different finite parts of the old field and degree bounds. -/
theorem independent {F : Type} [Field F] [Algebra F ℂ] (old : δ → ℂ)
    (hF : ∀ a : F, algebraMap F ℂ a ∈ IntermediateField.adjoin AlgNumbers (Set.range old))
    (z : I → ℂ)
    (tests : ∀ (s : Finset δ) (n : ℕ), ∃ (T : Type) (move : T → I → ℂ),
      Function.Surjective move ∧ Checked (joint old s z) (joint old s ∘ move) n) :
    AlgebraicIndependent F z := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨s, q, d, hd, he⟩ := finite_clear hF p
  obtain ⟨T, move, hm, ht⟩ := tests s q.totalDegree
  have hz : aeval (joint old s z) q = 0 := (he z).trans (by rw [hp, mul_zero])
  apply MvPolynomial.map_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
  apply MvPolynomial.funext
  intro y
  obtain ⟨t, rfl⟩ := hm y
  rw [MvPolynomial.eval_map, map_zero, map_zero]
  change aeval (move t) p = 0
  refine (mul_eq_zero.mp ?_).resolve_left hd
  rw [← he]
  exact ht.propagate q hz t

variable {U : Type} [AddCommGroup U] [Module ℂ U]

/-- Finite product tests for translations in the Kummer quotient, leaving each
chosen original benchmark coordinate fixed. -/
def FirstStage (z : I → ℂ) (X : I → U) : Prop :=
  ∀ s n, Checked (joint Character.values s z)
    (joint Character.values s ∘ firstMotion X z) n

/-- First-order independence from Kummer rank and the pure product tests,
including the finite clearing of all benchmark coefficients. -/
theorem FirstStage.independent {z : I → ℂ} {X : I → U}
    (H : FirstStage z X) (hX : LinearIndependent ℂ X) :
    AlgebraicIndependent comparisonField z :=
  Products.independent Character.values benchmark_coefficient z
    (fun s n => ⟨_, firstMotion X z, firstMotion_surjective hX z, H s n⟩)

end Products

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
