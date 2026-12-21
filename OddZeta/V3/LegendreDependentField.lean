module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreSelection
public import OddZeta.V3.BetaMotionRank
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreDependentField · v3.0.0

Equality of fields for arbitrary lists of marked points and a
rational basis. The common family may include two Gamma values.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta

namespace Samples

variable {I A : Type} {J : I → Type} {D : Samples J}
    {B : IntermediateField ℚ ℂ}

/-- Each member of the selected list occurs literally in the full
table, including the unchanged common entries. -/
theorem sublist (D : Samples J) (S : ∀ i, Set (J i)) (g : A → ℂ) :
    Set.range ((D.restrict S).core g) ⊆ Set.range (D.complete g) := by
  rintro _ ⟨a|a,rfl⟩
  · rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩
    · exact ⟨.inl (.inl (.inl i)),rfl⟩
    · exact ⟨.inl (.inl (.inr (.inl i))),rfl⟩
    · exact ⟨.inl (.inl (.inr (.inr (.inl i)))),rfl⟩
    · exact ⟨.inl (.inl (.inr (.inr (.inr (.inl ⟨i,j.val⟩))))),rfl⟩
    exact ⟨.inl (.inl (.inr (.inr (.inr (.inr ⟨i,j.val⟩))))),rfl⟩
  exact ⟨.inl (.inr a),rfl⟩

/-- Adjoining the complete values and every ordinary path agrees
exactly with adjoining three complete values and only basis paths.
The common initial list is arbitrary. -/
theorem Selection.field (s : D.Selection)
    (hB : algebraicClosure ℚ ℂ ≤ B) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (g : A → ℂ) :
    generated B (D.complete g) = generated B ((D.restrict s.S).core g) := by
  let L := generated B ((D.restrict s.S).core g)
  have hL : algebraicClosure ℚ ℂ ≤ L.restrictScalars ℚ :=
    fun _ hx => L.algebraMap_mem (⟨_,hB hx⟩ : B)
  have ht : 2*(Real.pi:ℂ)*Complex.I ∈ L.restrictScalars ℚ :=
    L.algebraMap_mem (⟨_,hT⟩ : B)
  have h (a) : (D.restrict s.S).ordinary a ∈ L.restrictScalars ℚ :=
    IntermediateField.subset_adjoin B _ ⟨.inl a,rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a|i,rfl⟩
    · rcases a with a|a
      · rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩
        · exact h (.inl i)
        · exact h (.inr (.inl i))
        · exact h (.inr (.inr (.inl i)))
        · exact (s.mem hL h i j).1
        exact (s.mem hL h i j).2
      exact IntermediateField.subset_adjoin B _ ⟨.inr a,rfl⟩
    exact complementary_E_mem (D.hm i) hL ht (h (.inl i))
      (h (.inr (.inl i))) (h (.inr (.inr (.inl i))))
  exact IntermediateField.adjoin.mono _ _ _ (D.sublist s.S g)

end Samples


end OddZeta.V3.Legendre

#lint+ docBlameThm
