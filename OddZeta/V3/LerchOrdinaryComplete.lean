module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchKummer
public import OddZeta.V3.LerchOrdinary

/-! # Joint independence and the full relation ideal for the ordinary table · v3.0.0

The infinite list is tested on finite sublists, each with its own geometric data.
The exceptional polynomials remain explicit before and after adjoining the benchmark.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open MvPolynomial Symbols

/-- Finite comparison data on the two successive coefficient fields. Both subgroups,
the arithmetic rows and the symbol tests may depend on the finite list. -/
structure FiniteTest {I : Type} [Fintype I] (w : I → ℕ) (z : I → ℂ) where
  /-- Arithmetic subgroup for the first-order list. -/
  H₁ : Subgroup Gamma
  /-- Its row presentations. -/
  R₁ : RowTheory H₁ ℚ_[2]
  /-- Coordinates for the Kummer quotient. -/
  U : Type
  /-- First-order directions on that quotient. -/
  X : First w → U → ℂ
  /-- Comparison after clearing denominators in the original benchmark. -/
  present₁ : RowExpansion R₁ comparisonField (firstValues w z)
    (firstMotion X (firstValues w z))
  /-- First-order rank. -/
  rank₁ : LinearIndependent ℂ X
  /-- Arithmetic subgroup for the higher orders. -/
  H₂ : Subgroup Gamma
  /-- Its row presentations. -/
  R₂ : RowTheory H₂ ℚ_[2]
  /-- Symbols in the higher orders. -/
  Y : Observed (fun i : Higher w => w i.val)
  /-- Comparison after adjoining the first-order coordinates. -/
  present₂ : ∀ p : MvPolynomial (Higher w) (firstField w z),
    Certificate R₂ Y (higherValues w z) p
  /-- Rank modulo all old ladders needed by each individual polynomial. -/
  rank₂ : ∀ p r, FreeMod (Y.X r) ((present₂ p).prior.B r)

/-- Both fixed-line tests are external and apply to the stated presentations. -/
def FiniteTest.Tests {I : Type} [Fintype I] {w : I → ℕ} {z : I → ℂ}
    (D : FiniteTest w z) : Prop := D.R₁.FixedLine ∧ D.R₂.FixedLine

/-- Consequence of the finite geometric and arithmetic inputs. -/
theorem FiniteTest.independent {I : Type} [Fintype I] {w : I → ℕ} {z : I → ℂ}
    (D : FiniteTest w z) (t : D.Tests) : AlgebraicIndependent comparisonField z :=
  independent_from_tests w z t.1 D.present₁ D.rank₁ t.2 D.present₂ D.rank₂

/-- The infinite retained ordinary list without duplicate indices. -/
abbrev Kept := {i : Ordinary // Retained i.val}

/-- The complementary list of the explicit ordinary exceptions. -/
abbrev Omitted := {i : Ordinary // ¬Retained i.val}

/-- The decomposition by the exact selection rule covers the whole list once. -/
def ordinarySplit : Omitted ⊕ Kept ≃ Ordinary :=
  (Equiv.sumComm ..).trans (Equiv.sumCompl fun i : Ordinary => Retained i.val)

/-- The actual value on the ordinary subfamily. -/
def ordinaryValue (i : Ordinary) : ℂ := i.val.value

/-- The retained entries as an infinite family. -/
def keptValue (i : Kept) : ℂ := ordinaryValue i.val

/-- The exceptions as an infinite family. -/
def omittedValue (i : Omitted) : ℂ := ordinaryValue i.val

/-- The explicit polynomial in the benchmark replacing an exceptional variable. -/
def omittedPolynomial (i : Omitted) : MvPolynomial Benchmark AlgNumbers :=
  exceptionPolynomial i.val.val.p i.val.val.k i.val.val.a

/-- The analytic identities are used before introducing any independence inputs. -/
theorem omitted_eval (i : Omitted) :
    omittedValue i = aeval Character.values (omittedPolynomial i) := by
  rw [omittedValue, ordinaryValue, i.val.val.value_at_one i.val.property]
  exact (aeval_exceptionPolynomial i.val.val.hp.one_lt
    ((excluded_iff _).mp i.property)).symm

/-- The same exceptional right side as a scalar after adjoining the benchmark. -/
def omittedConstant (i : Omitted) : comparisonField :=
  ⟨omittedValue i, by
    rw [omittedValue, ordinaryValue, i.val.val.value_at_one i.val.property]
    exact exception_mem_comparison i.val.val.hp.one_lt ((excluded_iff _).mp i.property)⟩

/-- All retained entries are simultaneously independent over the original comparison
field once the indicated finite tests have been supplied. -/
theorem kept_independent
    (D : ∀ t : Set Kept, [Fintype t] →
      FiniteTest (fun i : t => i.val.val.val.k) (fun i : t => keptValue i.val))
    (test : ∀ t : Set Kept, ∀ [Fintype t], (D t).Tests) :
    AlgebraicIndependent comparisonField keptValue := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  exact (D t).independent (test t)

/-- Any finite selection has the expected count of distinct retained coordinates. -/
theorem ordinary_count (h : AlgebraicIndependent comparisonField keptValue)
    (J : Finset Ordinary) :
    Algebra.trdeg comparisonField
      (IntermediateField.adjoin comparisonField (Set.range (fun i : J => ordinaryValue i.val))) =
      ((J.filter (fun i => Retained i.val)).card : Cardinal) := by
  let S := J.filter (fun i => Retained i.val)
  let e : S → J := fun i => ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
  let f : S → Kept := fun i => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
  let x : J → ℂ := fun i => ordinaryValue i.val
  have he : AlgebraicIndependent comparisonField (x ∘ e) :=
    h.comp f (fun _ _ h => Subtype.ext (congrArg (fun j : Kept => j.val) h))
  rw [← Fintype.card_coe]
  refine trdeg_selected he ?_
  intro i
  by_cases hi : Retained i.val.val
  · exact AffineAt.coordinate (x ∘ e) ⟨i.val, Finset.mem_filter.mpr ⟨i.property, hi⟩⟩
  · exact AffineAt.constant _ (omittedConstant ⟨i.val, hi⟩).property

/-- Complete Lerch (1) and the relation ideals on both sides of the benchmark
extension. Each retained or omitted index is present exactly once. -/
structure OrdinaryConclusion : Prop where
  /-- Joint independence with all the primitive noncritical values. -/
  joint : AlgebraicIndependent AlgNumbers (Sum.elim keptValue Character.values)
  /-- Every finite set has the predicted relative transcendence degree. -/
  degree : ∀ J : Finset Ordinary,
    Algebra.trdeg comparisonField
      (IntermediateField.adjoin comparisonField (Set.range (fun i : J => ordinaryValue i.val))) =
      ((J.filter (fun i => Retained i.val)).card : Cardinal)
  /-- After adjoining the benchmark, subtract the known scalars. -/
  relative : RingHom.ker (aeval (R := comparisonField) (Sum.elim omittedValue keptValue)) =
    Ideal.span (Set.range (fun i : Omitted =>
      (X (Sum.inl i) - C (omittedConstant i) : MvPolynomial (Omitted ⊕ Kept) comparisonField)))
  /-- Over the algebraic numbers the prime factorizations stay visible. -/
  absolute : RingHom.ker (aeval (R := AlgNumbers)
      (Sum.elim omittedValue (Sum.elim keptValue Character.values))) =
    Ideal.span (Set.range (knownRelations (fun i : Omitted =>
      rename (Sum.inr : Benchmark → Kept ⊕ Benchmark) (omittedPolynomial i))))

/-- The ordinary theorem and all of its polynomial relations from the comparison
systems and their fixed-line tests, without an independence hypothesis. -/
theorem ordinary_complete (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (D : ∀ t : Set Kept, [Fintype t] →
      FiniteTest (fun i : t => i.val.val.val.k) (fun i : t => keptValue i.val))
    (test : ∀ t : Set Kept, ∀ [Fintype t], (D t).Tests) : OrdinaryConclusion := by
  have h := kept_independent D test
  have hj := (joint_iff _).mpr ⟨Character.joint C tc, h⟩
  refine ⟨hj, ordinary_count h, ker_aeval_constants h omittedConstant (fun _ => rfl),
    ker_aeval_known hj (fun i => ?_)⟩
  rw [aeval_rename, omitted_eval]
  rfl

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
