module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreConclusion
public import OddZeta.V3.LegendreInstantiation
public import OddZeta.V3.LegendreMarking
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendrePrepared · v3.0.0

Single-call arithmetic and analytic package with an explicit
interface to the period comparison tests.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Elliptic
open scoped Classical

variable {I : Type} {J : I → Type} {p : I → ℕ}

/-- The explicit reciprocal prime inputs in the comparison table. -/
def samples (hp : ∀ i, (p i).Prime) (f : ∀ i, J i → ℕ) : Samples J where
  m i := parameter (p i)
  t i j := argument (sequence (hp i).one_lt (f i j))
  hm i := (parameters (hp i).one_lt (hp i).one_lt).1
  ht i j := (parameters (hp i).one_lt (sequence_gt_one (hp i).one_lt (f i j))).2
  algm i := by
    rw [Complex.ofReal_ratCast]
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ _)
  algt i j := by
    rw [Complex.ofReal_ratCast]
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ _)

variable [Fintype I] [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]

/-- All explicit finite arithmetic and analytic conclusions in one call.
The comparison criterion is stated as an implication from the finite
linear tests, independently of the unconditional field upper bound. -/
structure Prepared (hp : ∀ i, (p i).Prime) (f : ∀ i, J i → ℕ) : Prop where
  /-- All chosen endpoints have one finite number field of definition. -/
  finite : FiniteDimensional ℚ (rootField hp f)
  /-- Every arithmetic action over that field fixes the marked points. -/
  fixed : ∀ σ : Numbers ≃ₐ[ℚ] Numbers, (∀ z ∈ rootField hp f, σ z = z) → ∀ i j,
    action (p i) σ (chosenPath (hp i).one_lt (f i j)) = chosenPath (hp i).one_lt (f i j)
  /-- This is exactly the integral independence needed in the marking. -/
  points : ∀ i, LinearIndependent ℤ (fun j => chosenPath (hp i).one_lt (f i j))
  /-- The rational rank statement on the complex point group. -/
  rank : ∀ i, IndependentModTorsion (fun j => family (hp i).one_lt (f i j))
  /-- The signs chosen by the arithmetic construction agree with
  the positive analytic sheet. -/
  sheet : ∀ i j, (chosenRoot (hp i).one_lt (f i j):ℂ) =
    y ((samples hp f).m i) ((samples hp f).t i j)
  /-- The classical CM and isogeny criteria suffice for pure separation. -/
  separate : ∀ (CM : WeierstrassCurve ℚ → Prop)
    (Isogenous : WeierstrassCurve ℚ → WeierstrassCurve ℚ → Prop), Criteria CM Isogenous →
      (∀ i, ¬CM (curve (p i))) ∧
      (∀ i j, p i ≠ p j → ¬Isogenous (curve (p i)) (curve (p j)))
  /-- The exact determinant is a nonzero rational multiple of the Tate period. -/
  determinant : ∀ i, det ((samples hp f).M i) = (-1/4:ℂ)*(2*(Real.pi:ℂ)*Complex.I) ∧
    det ((samples hp f).M i) ≠ 0
  /-- Every retained coefficient is a nonzero algebraic scalar times
  the required entry, including the upper-triangle coordinates. -/
  retained : let D := samples hp f; ∀ a, ∃ c : ℂ, c ∈ algebraicClosure ℚ ℂ ∧ c ≠ 0 ∧
      Period.retained D.M D.x a = c * D.numbers a
  /-- No further coordinates are needed for the full array. -/
  upper : let D := samples hp f; ∀ B : IntermediateField ℚ ℂ, algebraicClosure ℚ ℂ ≤ B → 2*(Real.pi:ℂ)*Complex.I ∈ B →
      B ⊔ IntermediateField.adjoin ℚ (Set.range D.numbers) =
        B ⊔ IntermediateField.adjoin ℚ D.expanded
  /-- The remaining period comparison input is a family of finite linear tests. -/
  criterion : let D := samples hp f; ∀ B : IntermediateField ℚ ℂ, algebraicClosure ℚ ℂ ≤ B → 2*(Real.pi:ℂ)*Complex.I ∈ B →
      (∀ N : ℕ, LinearIndependent B (Period.table D.M D.x ∘ (Period.embed (N := N)))) →
        AlgebraicIndependent B D.numbers

/-- The explicit family satisfies all these conclusions for arbitrary
injectively selected finite sublists of its infinite prime sequences. -/
theorem prepare (hp : ∀ i, (p i).Prime) (ho : ∀ i, 2 < p i)
    (f : ∀ i, J i → ℕ) (hi : ∀ i, Function.Injective (f i)) : Prepared hp f := by
  let D := samples hp f
  exact {
    finite := rootField_finite hp f
    fixed := fun _ hs i j => action_chosen _ _ (rootField_fixed hs i j)
    points := fun i => (chosen_independent (hp i) (ho i)).comp (f i) (hi i)
    rank := fun i => (infinite_family (hp i) (ho i)).2.comp (f i) (hi i)
    sheet := fun i j => congrArg Complex.ofReal
      (ordinate_eq (hp i).one_lt (sequence_gt_one (hp i).one_lt (f i j)))
    separate := fun _ _ h => ⟨fun i => h.nonCM (hp i) (ho i),fun i j => h.separate (hp i) (hp j)⟩
    determinant := fun i => ⟨D.det_M i,determinant_ne_zero (D.hm i)⟩
    retained := D.scale
    upper := fun _ => D.field_eq
    criterion := fun _ => D.from_boxes
  }


end OddZeta.V3.Legendre

#lint+ docBlameThm
