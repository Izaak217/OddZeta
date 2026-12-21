module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreThirdField
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreThirdRank · v3.0.0

The contribution of any selection of ordered pairs on independent
lists, including the entire square.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Beta Cardinal

namespace Third

variable {I A L : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    {B : IntermediateField ℚ ℂ} {D : Samples J}

/-- Independence of the labelled upper triangle descends to each
subset and combines with the independent common entries. -/
theorem reduced_independent {g : A → ℂ} (hg : AlgebraicIndependent B g)
    (hi : AlgebraicIndependent (generated B g) D.numbers) (S : Set (Pair J)) :
    AlgebraicIndependent B (reduced D g S) := by
  have h := hi.comp _ (split J).symm.injective
  rw [← split_value] at h
  let e : Ordinary J ⊕ S → Ordinary J ⊕ Pair J := Sum.map id Subtype.val
  have he : Function.Injective e := Function.Injective.sumMap Function.injective_id
    Subtype.val_injective
  have hv : reduced D g S = Sum.elim (Sum.elim D.ordinary (value D ∘ upper) ∘ e) g := by
    funext a
    rcases a with (a|p)|a <;> rfl
  rw [hv]
  apply hg.sumElim_of_tower _ (h.comp _ he)
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨g a,IntermediateField.subset_adjoin B _ ⟨a,rfl⟩⟩,rfl⟩

variable [Fintype I] [∀ i, Fintype (J i)] [Finite A]

omit [∀ i, LinearOrder (J i)] in
/-- Count all ordinary entries and one additional coordinate per
distinct unordered third-kind label. -/
theorem count (A : Type) [Finite A] (S : Set (Pair J)) :
    #((Ordinary J ⊕ S) ⊕ A) =
      ↑(Nat.card A + (∑ i, (3 + 2*Fintype.card (J i))) + S.ncard : ℕ) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite S
  simp only [mk_fintype,Ordinary,Period.Label,Fintype.card_sum,Fintype.card_sigma,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← Finset.mul_sum]
  push_cast
  ring

/-- The arbitrary square-subset rule. The indexing list may even be
infinite, with repeats, since the family of endpoints is finite. -/
theorem selected_rank (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) {g : A → ℂ} (hg : AlgebraicIndependent B g)
    (hi : AlgebraicIndependent (generated B g) D.numbers) (b : L → Square J) :
    Algebra.trdeg B (generated B (table D g b)) =
      ↑(Nat.card A + (∑ i, (3 + 2*Fintype.card (J i))) +
        (Set.range (forget ∘ b)).ncard : ℕ) := by
  rw [field D hB hT,← count]
  exact (independent_iff_trdeg _ _).mp (reduced_independent hg hi _)

/-- For the entire square, the number of pairs on a curve with r
points is binomial(r+1,2), including diagonal labels. -/
theorem full_rank (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) {g : A → ℂ} (hg : AlgebraicIndependent B g)
    (hi : AlgebraicIndependent (generated B g) D.numbers) :
    Algebra.trdeg B (generated B (table D g (id : Square J → Square J))) =
      ↑(Nat.card A + ∑ i, (3 + 2*Fintype.card (J i) +
        Nat.choose (Fintype.card (J i) + 1) 2) : ℕ) := by
  have hs : Function.Surjective (forget (J := J)) := fun p => ⟨upper p,forget_upper p⟩
  rw [selected_rank hB hT hg hi,Function.comp_id,Set.range_eq_univ.mpr hs,
    Set.ncard_univ]
  simp only [Nat.card_eq_fintype_card,Pair,Fintype.card_sigma,Sym2.card,Finset.sum_add_distrib,
    add_assoc]

end Third


end OddZeta.V3.Legendre

#lint+ docBlameThm
