module

import Batteries.Tactic.Lint
public import OddZeta.V3.TateQuotient
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Relations on a reduced row and descent in weight · v3.0.0

Ordering observations from high to low makes a triangular translation
sufficient. No independence of the old observations is required.
-/

@[expose] public section

namespace OddZeta.V3

open MvPolynomial

variable {K G F δ σ : Type} [Field K] [Group G] [Field F] [Algebra F ℂ]

/-- Data for the compatible quotient of a tensor construction. -/
structure ReducedRow (R : RowTheory G K) where
  /-- A basis of the quotient. -/
  ι : Type
  /-- Finiteness of the quotient. -/
  finite : Fintype ι
  /-- Arithmetic action. -/
  A : FilteredAction ι G K
  /-- Marked row. -/
  e : (ι → K) →ₗ[K] K
  /-- Arithmetic row table. -/
  u : G → ι → K
  /-- Period row. -/
  v : ι → ℂ
  /-- Coordinates of the translates. -/
  pairing : ∀ x : ι → K, ∀ g, ∑ i, x i * u g i = e (A.act g x)
  /-- Admissibility of the quotient. -/
  adm : R.presented ι u v
  /-- Arithmetic comparison on every Tate grade. -/
  cmp : ∀ H : Subgroup G, H.index ≠ 0 → ∀ m, m ≤ A.height → A.TateComparison e H m

attribute [instance] ReducedRow.finite

/-- The translated row spans over all the required subgroups. -/
theorem ReducedRow.dense {R : RowTheory G K} (Q : ReducedRow R)
    (H : Subgroup G) (hH : H.index ≠ 0) :
    Submodule.span K (Set.range fun g : H => Q.u g.val) = ⊤ :=
  Q.A.span Q.e H (Q.cmp H hH) Q.u Q.pairing

/-- A column killed by the numerical row vanishes in the reduced quotient. -/
theorem ReducedRow.column {R : RowTheory G K} (Q : ReducedRow R) (test : R.FixedLine)
    (c : Q.ι → AlgNumbers) (hc : ∑ i, algebraMap AlgNumbers ℂ (c i) * Q.v i = 0) :
    c = 0 :=
  test _ _ _ Q.adm Q.dense c hc

/-- Simultaneous factorization on every finite list of observations. A single
denominator clears the old coefficients. Columns are algebraic and unchanged
when the row moves. -/
def RowExpansion (R : RowTheory G K) (F : Type) [Field F] [Algebra F ℂ]
    (z : σ → ℂ) (moved : δ → σ → ℂ) : Prop :=
  ∀ (J : Type) [Fintype J] (p : J → MvPolynomial σ F), ∃ (Q : ReducedRow R)
    (c : J → Q.ι → AlgNumbers) (r : ℂ) (v' : δ → Q.ι → ℂ), r ≠ 0 ∧
      (∀ j, (∑ i, algebraMap AlgNumbers ℂ (c j i) * Q.v i) = r * aeval z (p j)) ∧
      ∀ j g, (∑ i, algebraMap AlgNumbers ℂ (c j i) * v' g i) = r * aeval (moved g) (p j)

/-- Vanishing propagates to every translated row in the expansion. -/
theorem propagate {R : RowTheory G K} (test : R.FixedLine)
    {z : σ → ℂ} {moved : δ → σ → ℂ}
    (h : RowExpansion R F z moved) (p : MvPolynomial σ F) (hp : aeval z p = 0) :
    ∀ g, aeval (moved g) p = 0 := by
  obtain ⟨Q, c, r, v, hr, e, he⟩ := h Unit (fun _ => p)
  have hc := Q.column test (c ()) ((e ()).trans (by rw [hp, mul_zero]))
  intro g
  apply (mul_eq_zero.mp _).resolve_left hr
  rw [← he () g, hc]
  simp

/-- Observation i may move to any value without affecting the lower observations
or the other observations of its weight that follow it in the order. -/
def Moves {n : ℕ} (z : Fin n → ℂ) (moved : δ → Fin n → ℂ) : Prop :=
  ∀ i y, ∃ g, moved g i = y ∧ ∀ j, i < j → moved g j = z j

/-- Specialize the leading variable at a coefficient-field scalar. -/
theorem leading_eval {n : ℕ} (x : Fin n → ℂ) (y : F) (p : MvPolynomial (Fin (n+1)) F) :
    aeval x (Polynomial.eval (C y) (finSuccEquiv F n p)) =
      aeval (Fin.cons (algebraMap F ℂ y) x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add _ _ hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp, map_mul, aeval_X]
    cases i using Fin.cases with
    | zero => simp [finSuccEquiv_apply]
    | succ i => simp [finSuccEquiv_apply]

/-- Elimination in decreasing weight. Each coefficient remains a polynomial
over the original field, which may already contain the whole old towers. -/
theorem descent {n : ℕ} [Infinite F] {z : Fin n → ℂ} {moved : δ → Fin n → ℂ}
    (h : ∀ p : MvPolynomial (Fin n) F, aeval z p = 0 → ∀ g, aeval (moved g) p = 0)
    (hm : Moves z moved) : AlgebraicIndependent F z := by
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ n ih =>
    let x : Fin n → ℂ := fun j => z j.succ
    let v : δ → Fin n → ℂ := fun g j => moved g j.succ
    have ht : AlgebraicIndependent F x := by
      apply ih (moved := v)
      · intro q hq g
        have e := h (rename Fin.succ q) (by rw [aeval_rename]; exact hq) g
        rw [aeval_rename] at e
        exact e
      · intro i y
        obtain ⟨g, hg, he⟩ := hm i.succ y
        exact ⟨g, hg, fun j hj => he j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply (finSuccEquiv F n).injective
    rw [map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.image (C_injective (σ := Fin n) (R := F)).injOn).mono
    rintro _ ⟨y, _, rfl⟩
    apply (algebraicIndependent_iff.mp ht)
    rw [leading_eval]
    obtain ⟨g, hg, he⟩ := hm 0 (algebraMap F ℂ y)
    have eq : Fin.cons (algebraMap F ℂ y) x = moved g := by
      funext j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hg.symm
      | succ j => simpa only [Fin.cons_succ, x] using (he _ (Fin.succ_pos j)).symm
    rw [eq]
    exact h p hp g

/-- A relative numerical criterion via the reduced row, with the geometric
and movement data separated from the external fixed-line test. -/
theorem relative {n : ℕ} [Infinite F] {R : RowTheory G K} (test : R.FixedLine)
    {z : Fin n → ℂ} {moved : δ → Fin n → ℂ}
    (present : RowExpansion R F z moved) (hm : Moves z moved) :
    AlgebraicIndependent F z :=
  descent (propagate test present) hm

end OddZeta.V3

#lint+ docBlameThm
