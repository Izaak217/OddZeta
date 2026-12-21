module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodFibre

/-! # Total-degree moments inside two polynomial rectangles · v3.0.0

Each total-degree moment of a concatenation embeds into one pair
of total-degree moment families, with simultaneous control of the
two degree cutoffs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


open Period (moments Powers)
open scoped Classical

variable {U Y F : Type} [Fintype U] [Fintype Y] [Field F] [Algebra F ℂ] {N : ℕ}

/-- Split a multi-index into its two disjoint sets of variables. -/
def splitPower (j : Powers (U ⊕ Y) N) : Powers U N × Powers Y N := by
  have h := j.property
  rw [Fintype.sum_sum_type] at h
  exact (⟨fun i => j.val (.inl i),(Nat.le_add_right _ _).trans h⟩,
    ⟨fun i => j.val (.inr i),(Nat.le_add_left _ _).trans h⟩)

/-- The two restricted lists of exponents determine the whole multi-index. -/
theorem splitPower_injective :
    Function.Injective (splitPower (U := U) (Y := Y) (N := N)) := by
  intro i j h
  apply Subtype.ext
  funext t
  rcases t with t|t
  · exact congrArg (fun z : Powers U N × Powers Y N => z.1.val t) h
  · exact congrArg (fun z : Powers U N × Powers Y N => z.2.val t) h

/-- The arithmetic and numerical moments have the same multiplicative split. -/
theorem splitMoment (x : U → ℂ) (y : Y → ℂ) (j : Powers (U ⊕ Y) N) :
    moments N (Sum.elim x y) j =
      moments N x (splitPower j).1 * moments N y (splitPower j).2 := by
  rw [moments,Fintype.prod_sum_type]
  rfl

/-- Rectangle tests suffice for the union of the two coordinate lists. -/
theorem of_pair_moments [CharZero F] [Infinite F] (x : U → ℂ) (y : Y → ℂ)
    (h : ∀ N, LinearIndependent F (fun j : Powers U N × Powers Y N =>
      moments N x j.1 * moments N y j.2)) : AlgebraicIndependent F (Sum.elim x y) := by
  apply Period.of_moments
  intro n
  have he : moments n (Sum.elim x y) = (fun j : Powers U n × Powers Y n =>
      moments n x j.1 * moments n y j.2) ∘ splitPower := funext (splitMoment x y)
  rw [he]
  exact (h n).comp _ splitPower_injective
end OddZeta.V3.Symplectic

#lint+ docBlameThm
