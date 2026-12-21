module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreThirdOrder
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreThirdField · v3.0.0

Field equality for arbitrary selected third-kind paths, with all
ordinary and complementary readings present.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Beta

namespace Third

variable {I A L : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    {B U : IntermediateField ℚ ℂ}

/-- The given ordered third-kind readings with all complete and ordinary
coordinates, together with a common list g. -/
def table (D : Samples J) (g : A → ℂ) (b : L → Square J) :
    ((Ordinary J ⊕ A) ⊕ I) ⊕ L → ℂ := Sum.elim (D.complete g) (value D ∘ b)

/-- An upper-triangular entry for every unordered pair actually seen. -/
def reduced (D : Samples J) (g : A → ℂ) (S : Set (Pair J)) :
    (Ordinary J ⊕ S) ⊕ A → ℂ :=
  Sum.elim (Sum.elim D.ordinary (fun j : S => value D (upper j))) g

omit [∀ i, LinearOrder (J i)] in
/-- Transposing a single ordered label does not affect membership over
the ordinary coordinates and the algebraic scalars. -/
theorem transpose (D : Samples J) (hU : algebraicClosure ℚ ℂ ≤ U)
    (h : ∀ a, D.ordinary a ∈ U) (i : I) (j k : J i)
    (hp : value D ⟨i,j,k⟩ ∈ U) : value D ⟨i,k,j⟩ ∈ U := by
  have ha (a : J i) := hU (A_mem (D.hm i) (D.ht i a) (D.algm i) (D.algt i a))
  have hf (a : J i) := h (.inr (.inr (.inr (.inl ⟨i,a⟩))))
  have hg (a : J i) := h (.inr (.inr (.inr (.inr ⟨i,a⟩))))
  exact reversed_mem (D.hm i) (D.ht i j) (D.ht i k) (ha j) (ha k)
    (hf j) (hg j) (hf k) (hg k) hp

/-- Equivalence of the ordered and the sorted value in every such
intermediate field. -/
theorem upper_iff (D : Samples J) (hU : algebraicClosure ℚ ℂ ≤ U)
    (h : ∀ a, D.ordinary a ∈ U) (p : Square J) :
    value D (upper (forget p)) ∈ U ↔ value D p ∈ U := by
  obtain ⟨i,j,k⟩ := p
  change value D ⟨i,min j k,max j k⟩ ∈ U ↔ value D ⟨i,j,k⟩ ∈ U
  rcases le_total j k with hk|hk
  · rw [min_eq_left hk,max_eq_right hk]
  rw [min_eq_right hk,max_eq_left hk]
  exact ⟨transpose D hU h i k j,transpose D hU h i j k⟩

/-- Exact field reduction for any selection from the full square.
No independence assumption and no restriction on repeated labels. -/
theorem field (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) (g : A → ℂ) (b : L → Square J) :
    generated B (table D g b) = generated B (reduced D g (Set.range (forget ∘ b))) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · let V := generated B (reduced D g (Set.range (forget ∘ b)))
    have hU : algebraicClosure ℚ ℂ ≤ V.restrictScalars ℚ :=
      fun _ hx => V.algebraMap_mem (⟨_,hB hx⟩ : B)
    have ht : 2*(Real.pi:ℂ)*Complex.I ∈ V.restrictScalars ℚ :=
      V.algebraMap_mem (⟨_,hT⟩ : B)
    have h (a) : D.ordinary a ∈ V.restrictScalars ℚ :=
      IntermediateField.subset_adjoin B _ ⟨.inl (.inl a),rfl⟩
    rintro _ ⟨a|l,rfl⟩
    · rcases a with (a|a)|i
      · exact h a
      · exact IntermediateField.subset_adjoin B _ ⟨.inr a,rfl⟩
      exact complementary_E_mem (D.hm i) hU ht (h (.inl i))
        (h (.inr (.inl i))) (h (.inr (.inr (.inl i))))
    apply (upper_iff D hU h (b l)).mp
    exact IntermediateField.subset_adjoin B _ ⟨.inl (.inr ⟨_,l,rfl⟩),rfl⟩
  let V := generated B (table D g b)
  have hU : algebraicClosure ℚ ℂ ≤ V.restrictScalars ℚ :=
    fun _ hx => V.algebraMap_mem (⟨_,hB hx⟩ : B)
  have h (a) : D.ordinary a ∈ V.restrictScalars ℚ :=
    IntermediateField.subset_adjoin B _ ⟨.inl (.inl (.inl a)),rfl⟩
  rintro _ ⟨(a|⟨_,l,rfl⟩)|a,rfl⟩
  · exact h a
  · apply (upper_iff D hU h (b l)).mpr
    exact IntermediateField.subset_adjoin B _ ⟨.inr l,rfl⟩
  exact IntermediateField.subset_adjoin B _ ⟨.inl (.inl (.inr a)),rfl⟩

end Third


end OddZeta.V3.Legendre

#lint+ docBlameThm
