module

import Batteries.Tactic.Lint
public import OddZeta.V3.SymbolRows
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Finite old towers and triangular orbits · v3.0.0

A polynomial uses only a finite part of the coefficient field. The old
symbols in a test are for individual ladders of that finite part, at each
bracket length, including the ladders taller than that bracket.
-/

@[expose] public section

namespace OddZeta.V3.Symbols

open Finset MvPolynomial

variable {ι : Type} [Fintype ι] {w : ι → ℕ}

/-- Indices of one exact weight, without a chosen ordering. -/
abbrev Grade (w : ι → ℕ) (r : ℕ) := {i : ι // w i = r}

/-- All the new symbols on one grade and the tests of that grade. -/
structure Observed (w : ι → ℕ) where
  /-- The test domain, for example tuples of linear functionals. -/
  T : ℕ → Type
  /-- The observed symbol at a given grade evaluated on a test. -/
  X : ∀ r, Grade w r → T r → ℂ

/-- A finite collection of old ladders, dependent ones allowed. -/
structure Prior (D : Observed w) where
  /-- Indices of the old ladders. -/
  old : Type
  /-- Only a finite list is required for each cleared relation. -/
  finite : Fintype old
  /-- The individual matrix entries, extended by zero above a ladder. -/
  B : ∀ r, old → D.T r → ℂ

attribute [instance] Prior.finite

/-- A translated row can be acted upon by each span element annihilating
all the old ladders. No freeness of its observed coordinates is assumed. -/
structure Motion {D : Observed w} (P : Prior D) (z : ι → ℂ) where
  /-- Set of possible observations, after fixing the old data. -/
  orbit : Set (ι → ℂ)
  /-- The original point. -/
  start : z ∈ orbit
  /-- Diagonal scaling factor at the given grade. -/
  scale : ℕ → ℂ
  /-- Every Tate factor is nonzero. -/
  unit : ∀ r, scale r ≠ 0
  /-- Operation by homogeneous directions. -/
  move : ∀ r, ∀ x ∈ orbit, ∀ v : Grade w r ⊕ P.old → ℂ,
    v ∈ Submodule.span ℂ (Set.range (flip (Sum.elim (D.X r) (P.B r)))) →
    (∀ o, v (.inr o) = 0) →
    ∃ y ∈ orbit, (∀ j : Grade w r, y j.val = x j.val + v (.inl j) * scale r) ∧
      ∀ i, w i < r → y i = x i

variable {D : Observed w} {P : Prior D} {z : ι → ℂ}

/-- Starting at the lowest weight, set each block without moving previously
set coordinates. All the operators are taken for the same finite test. -/
theorem Motion.full (A : Motion P z) (h : ∀ r, FreeMod (D.X r) (P.B r)) (b : ι → ℂ) :
    b ∈ A.orbit := by
  classical
  have hstep (m : ℕ) : ∃ x ∈ A.orbit, ∀ i, w i < m → x i = b i := by
    induction m with
    | zero => exact ⟨z, A.start, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ r ih =>
      obtain ⟨x, hx, eq⟩ := ih
      let v : Grade w r → ℂ := fun i => (b i - x i) / A.scale r
      obtain ⟨y, hy, he, hl⟩ := A.move r x hx _ (prescribe (h r) v) (fun _ => rfl)
      refine ⟨y, hy, fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hij|hij
      · exact (he ⟨i,hij⟩).trans (by simp [v, div_mul_cancel₀ _ (A.unit r)])
      · exact (hl i hij).trans (eq i hij)
  obtain ⟨x, hx, eq⟩ := hstep (univ.sup w + 1)
  have hxb : x = b := funext fun i => eq i (Nat.lt_succ_of_le (le_sup (mem_univ i)))
  rwa [← hxb]

variable {K G F : Type} [Field K] [Group G] [Field F] [Algebra F ℂ]

/-- Each polynomial admits a finite list of old symbols and an expansion
on the reduced tensor row after one clearing of its denominators. -/
structure Certificate (R : RowTheory G K) (D : Observed w) (z : ι → ℂ)
    (p : MvPolynomial ι F) where
  /-- All individual old ladders needed here. -/
  prior : Prior D
  /-- The orbit for this finite test. -/
  action : Motion prior z
  /-- The arithmetic quotient row. -/
  Q : ReducedRow R
  /-- The algebraic column representing the cleared polynomial. -/
  c : Q.ι → AlgNumbers
  /-- The common value of the denominator along this orbit. -/
  den : ℂ
  /-- Clear at a regular value. -/
  nz : den ≠ 0
  /-- Numerical comparison. -/
  start : (∑ i, algebraMap AlgNumbers ℂ (c i) * Q.v i) = den * aeval z p
  /-- Factorization on the translated rows with the same column. -/
  row : ∀ x ∈ action.orbit, ∃ v : Q.ι → ℂ,
    (∑ i, algebraMap AlgNumbers ℂ (c i) * v i) = den * aeval x p

/-- A symbol criterion applied to cleared polynomials one at a time.
The rank condition only concerns finitely many old and new rows each time. -/
theorem criterion {R : RowTheory G K} (test : R.FixedLine)
    (present : ∀ p : MvPolynomial ι F, Certificate R D z p)
    (rank : ∀ p r, FreeMod (D.X r) ((present p).prior.B r)) :
    AlgebraicIndependent F z := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  let W := present p
  have h := W.Q.column test W.c (W.start.trans (by rw [hp, mul_zero]))
  have hz (x : ι → ℂ) : aeval x p = 0 := by
    obtain ⟨v, hv⟩ := W.row x (W.action.full (rank p) x)
    apply (mul_eq_zero.mp _).resolve_left W.nz
    rw [← hv, h]
    simp
  apply MvPolynomial.map_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_map, map_zero, map_zero]
  exact hz x

end OddZeta.V3.Symbols

#lint+ docBlameThm
