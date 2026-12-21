module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchHighRank
public import OddZeta.V3.LerchCoefficients

/-! # From the arithmetic class tests to the numerical rank theorem · v3.0.0

Every observed row below is specified by its actual index. The remaining rank inputs
refer to projected complementary classes and the low-order rotation tests. The two
endpoint ranks, the higher prime separation and the marked column are derived here.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols MvPolynomial

variable {I O T V P W U : Type} [Fintype I] [Fintype O]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    {J : Finset Index} {D : Places V P} {E : D.Exterior W}

/-- An independent list is free modulo rows that vanish on all the same tests. -/
theorem free_of_zero {X : I → T → ℂ} (hi : LinearIndependent ℂ X)
    (old : O → T → ℂ) (h0 : ∀ o t, old o t = 0) : FreeMod X old := by
  intro c d h
  apply Fintype.linearIndependent_iff.mp hi c
  funext t
  have ht := h t
  simpa only [h0, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ht

/-- Original index of each selected observation of order at least two. -/
def higherIndices (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) (i : Higher (selectedWeight A B)) :
    Index := (selected A B i.val).val

/-- Distinctness uses only the disjoint index partition and the two basis selections. -/
theorem higherIndices_injective (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) : Function.Injective (higherIndices A B) :=
  fun _ _ h => Subtype.ext (selected_injective A B (Subtype.ext h))

/-- The complete lower test at orders two and above. The old systems need only
vanish on the specific tests used for separation at the given grade. -/
theorem all_higher_free (C : ExteriorCoordinates E)
    (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) (rot : T → Test V ℂ 0)
    (hz : ∀ t x, EndpointArgument x → symbol (-D.v (1 - x)) (D.v x) (rot t) = 0)
    (hr : LinearIndependent ℂ (fun i : RegularSecond J =>
      fun t => regularSymbol D.v i.val.val (rot t)))
    (rank : ∀ r, 3 ≤ r → D.PrimeRanks (higherIndices A B) r)
    (other : Higher (selectedWeight A B) → ℂ) (r : ℕ)
    (old : O → Test V ℂ (r - 2) ⊕ Unit → ℂ)
    (hm : ∀ o, old o (.inr ()) = 0)
    (hl : r = 2 → ∀ o t, old o (.inl t) = 0)
    (hp : 3 ≤ r → ∀ o q f, old o (.inl (D.primeTest r q f)) = 0) :
    FreeMod ((observedRows D.v (higherIndices A B) other).X r) old := by
  apply observed_free D.v (higherIndices A B) (higherIndices_injective A B) other r old hm
  by_cases h₂ : r = 2
  · subst r
    let f : Unmarked (higherIndices A B) 2 → Grade (selectedWeight A B) 2 :=
      fun i => ⟨i.val.val.val, i.val.property⟩
    have hf : Function.Injective f := by
      intro i j h
      exact Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun t : Grade (selectedWeight A B) 2 => t.val) h)))
    apply free_of_zero _ _ (hl rfl)
    exact (second_independent C A B rot hz hr).comp f hf
  by_cases h₃ : 3 ≤ r
  · exact D.high_free (higherIndices A B) h₃ (rank r h₃) _ (hp h₃)
  intro c d _ i
  have hi : 2 ≤ r := i.val.property ▸ i.val.val.property
  omega

/-- The remaining rank inputs refer to actual complementary classes. In particular
there is no separate independence input for either low-order endpoint basis or for
the exceptional tower at any grade. -/
structure ClassRanks (J : Finset Index) (D : Places V P) (E : D.Exterior W)
    (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) where
  /-- Coordinate realization of the alternating pairing. -/
  exterior : ExteriorCoordinates E
  /-- Test coordinates on the quotient by abelian classes. -/
  U : Type
  /-- The quotient projection. -/
  project : V →ₗ[ℂ] (U → ℂ)
  /-- It annihilates the abelian subspace. -/
  abelian : ∀ z ∈ D.space, project z = 0
  /-- Rotation rank of first-order nonendpoints. -/
  first : LinearIndependent ℂ
    (fun i : RegularFirst J => i.val.val.firstClass (project ∘ D.v))
  /-- The rotation tests for order two. -/
  T : Type
  /-- The actual pair of first letters at each such test. -/
  rot : T → Test V ℂ 0
  /-- Separation from abelian pairs. -/
  vanish : ∀ t x, EndpointArgument x → symbol (-D.v (1 - x)) (D.v x) (rot t) = 0
  /-- Rotation rank of second-order nonendpoints. -/
  second : LinearIndependent ℂ (fun i : RegularSecond J =>
    fun t => regularSymbol D.v i.val.val (rot t))
  /-- Complementary classes modulo the prime line at each fixed prime and grade. -/
  higher : ∀ r, 3 ≤ r → D.PrimeRanks (higherIndices A B) r

variable {A : Selection (matrixOne J (D.diff ∘ D.v))}
  {B : Selection (matrixTwo J D.v E.pair)}

/-- The first-order Kummer row reconstructed from the actual projections. -/
def ClassRanks.firstRow (L : ClassRanks J D E A B) (t : First (selectedWeight A B)) :
    (L.U → ℂ) × (P → ℂ) :=
  firstDirections D (L.project ∘ D.v) (selected A B t.val).val

/-- All first-order symbols have full rank over the complex numbers. -/
theorem ClassRanks.first_independent (L : ClassRanks J D E A B) :
    LinearIndependent ℂ L.firstRow :=
  firstDirections_independent A B (fun _ h => L.abelian _ (D.arguments h)) L.first

/-- Old rows need to vanish on the extra marked direction, on the ordinary order-two
tests and on the prime-isolating tests in higher grades. -/
def OldVanishing (D : Places V P) (r : ℕ)
    (old : O → Test V ℂ (r - 2) ⊕ Unit → ℂ) : Prop :=
  (∀ o, old o (.inr ()) = 0) ∧
  (r = 2 → ∀ o t, old o (.inl t) = 0) ∧
  (3 ≤ r → ∀ o q f, old o (.inl (D.primeTest r q f)) = 0)

variable {G K G' K' : Type} [Group G] [Field K] [Group G'] [Field K']
  {R : RowTheory G K} {R' : RowTheory G' K'}

/-- Formula (3), the whole affine ideal and joint independence with the complete
benchmark. Both the weight-one and the higher symbols are now fixed by their actual
argument rows. The remaining assumptions are the comparisons, the indicated arithmetic
class ranks, and the fixed-line tests. -/
theorem synthesis_from_classes (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (L : ClassRanks J D E A B)
    (test₁ : R.FixedLine)
    (present₁ :
      let z := firstValues (selectedWeight A B) (entries J ∘ selected A B)
      RowExpansion R comparisonField z (firstMotion L.firstRow z))
    (other : Higher (selectedWeight A B) → ℂ)
    (test₂ : R'.FixedLine)
    (present₂ :
      let w := selectedWeight A B
      let z := entries J ∘ selected A B
      ∀ p : MvPolynomial (Higher w) (firstField w z),
        Certificate R' (observedRows D.v (higherIndices A B) other) (higherValues w z) p)
    (old : ∀ p r, OldVanishing D r ((present₂ p).prior.B r)) :
    Conclusion J D E A B := by
  refine synthesis C tc J D E A B test₁ present₁ L.first_independent test₂
    (Y := observedRows D.v (higherIndices A B) other) present₂ ?_
  intro p r
  exact all_higher_free L.exterior A B L.rot L.vanish L.second L.higher other r _
    (old p r).1 (old p r).2.1 (old p r).2.2

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
