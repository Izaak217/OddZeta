module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

All ordinary values, including the paths at omitted endpoints, already
belong to the field of the chosen basis paths and the compact entries.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} {E : IntermediateField ℚ ℂ}

/-- Early values with all ordinary periods and path readings adjoined. -/
abbrev ordinaryBase (E : IntermediateField ℚ ℂ) (D : Samples J) :=
  (generated E D.ordinary).restrictScalars ℚ

/-- The early field embeds in the ordinary field. -/
theorem early_le (E : IntermediateField ℚ ℂ) (D : Samples J) : E ≤ ordinaryBase E D :=
  fun _ hx => (generated E D.ordinary).algebraMap_mem (⟨_,hx⟩ : E)

/-- The field used for the relative increment contains every old term. -/
theorem ground (D : Samples J) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) : Ground D (ordinaryBase E D) :=
  ⟨hE.trans (early_le E D),early_le E D hT,fun a => IntermediateField.subset_adjoin E _ ⟨a,rfl⟩⟩

/-- Equality with the actual field on any rational basis of the marked list. -/
theorem base_eq (s : D.Selection) (hE : algebraicClosure ℚ ℂ ≤ E) :
    ordinaryBase E D = ordinaryBase E (D.restrict s.S) := by
  suffices he : generated E D.ordinary = generated E (D.restrict s.S).ordinary by
    exact congrArg (fun K : IntermediateField E ℂ => K.restrictScalars ℚ) he
  have h (a) : (D.restrict s.S).ordinary a ∈ ordinaryBase E (D.restrict s.S) :=
    IntermediateField.subset_adjoin E _ ⟨a,rfl⟩
  have ha := hE.trans (early_le E (D.restrict s.S))
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨a,rfl⟩
    rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩
    · exact h (.inl i)
    · exact h (.inr (.inl i))
    · exact h (.inr (.inr (.inl i)))
    · exact (s.mem ha h i j).1
    exact (s.mem ha h i j).2
  rintro _ ⟨a,rfl⟩
  apply IntermediateField.subset_adjoin E
  rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  · exact ⟨.inr (.inr (.inl i)),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inl ⟨i,j.val⟩))),rfl⟩
  exact ⟨.inr (.inr (.inr (.inr ⟨i,j.val⟩))),rfl⟩

variable [Finite I] [∀ i, Finite (J i)] [∀ i, LinearOrder (J i)] {s : D.Selection}

/-- The elliptic comparison is needed only for the basis of the marked
points. Normalization of upper entries is invertible over the ordinary field. -/
theorem triangle_independent (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    (hi : AlgebraicIndependent E (D.restrict s.S).numbers) :
    AlgebraicIndependent (ordinaryBase E D) (triangle s) := by
  rw [base_eq s hE]
  let D' := D.restrict s.S
  have hp : AlgebraicIndependent (ordinaryBase E D') (value D' ∘ upper) :=
    (chosen_independent hi Set.univ).comp (fun u => ⟨u,Set.mem_univ _⟩)
      (fun _ _ h => congrArg Subtype.val h)
  rw [independent_iff_trdeg] at hp ⊢
  rw [(ground D' hE hT).field upper] at hp
  exact hp

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
