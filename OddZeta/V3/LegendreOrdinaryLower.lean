module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentRank
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreOrdinaryLower · v3.0.0

Passing from the geometric three-kind table on a basis to the rank
of ordinary paths on an arbitrary list.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta TensorProduct

namespace Samples

variable {I A : Type} {J : I → Type} {D : Samples J}
    {B : IntermediateField ℚ ℂ}

/-- Selected displacements are independent modulo torsion in the
actual elliptic group, before rationalization. -/
theorem Selection.points (s : D.Selection) (i : I) :
    IndependentModTorsion (fun j : s.S i => marked (D.hm i) (D.t i j)) := by
  rw [independent_iff]
  apply LinearIndependent.of_comp (TensorProduct.mk ℤ ℚ (RealPoints (D.m i)) 1)
  exact (s.independent i).restrict_scalars' ℤ

variable [∀ i, LinearOrder (J i)]

/-- Embed the ordinary slots into the three-kind labelling, leaving both ordinary paths and all
three compact entries unchanged. -/
def ordinarySlot (J : I → Type) [∀ i, LinearOrder (J i)] :
    Ordinary J ↪ Period.Label I (Slots J) where
  toFun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl i)) => .inr (.inr (.inl i))
    | .inr (.inr (.inr (.inl ⟨i,j⟩))) => .inr (.inr (.inr ⟨i,j,.inl ()⟩))
    | .inr (.inr (.inr (.inr ⟨i,j⟩))) => .inr (.inr (.inr ⟨i,j,.inr (.inl ())⟩))
  inj' := by
    let back : Period.Label I (Slots J) → Ordinary J
      | .inl i => .inl i
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr (.inl i)) => .inr (.inr (.inl i))
      | .inr (.inr (.inr ⟨i,j,.inl _⟩)) => .inr (.inr (.inr (.inl ⟨i,j⟩)))
      | .inr (.inr (.inr ⟨i,j,.inr _⟩)) => .inr (.inr (.inr (.inr ⟨i,j⟩)))
    apply Function.LeftInverse.injective (g := back)
    rintro (i|i|i|⟨i,j⟩|⟨i,j⟩) <;> rfl

/-- Independence passes from the original three-kind geometric table
on independent points to the subfamily of ordinary paths. -/
theorem ordinary_independent (D : Samples J) {L : Type} [Field L] [Algebra L ℂ]
    (hi : AlgebraicIndependent L D.numbers) : AlgebraicIndependent L D.ordinary := by
  have he : D.ordinary = D.numbers ∘ ordinarySlot J := by
    funext a
    rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩ <;> rfl
  rw [he]
  exact hi.comp _ (ordinarySlot J).injective

variable [Fintype I] [∀ i, Finite (J i)] [Finite A]

/-- The full rank of the ordinary table follows from the geometric
independence input on one basis of the actual displacements, together
with independence of the common initial family g. -/
theorem Selection.rank (s : D.Selection) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) {g : A → ℂ}
    (hg : AlgebraicIndependent B g)
    (hi : AlgebraicIndependent (generated B g) (D.restrict s.S).numbers) :
    Algebra.trdeg B (generated B (D.complete g)) =
      ↑(Nat.card A + ∑ i, (3 + 2*pointRank (D.hm i) (D.t i)) : ℕ) := by
  apply (s.sharp hB hT g).mpr
  apply hg.sumElim_of_tower _ ((D.restrict s.S).ordinary_independent hi)
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨g a,IntermediateField.subset_adjoin B _ ⟨a,rfl⟩⟩,rfl⟩

end Samples


end OddZeta.V3.Legendre

#lint+ docBlameThm
