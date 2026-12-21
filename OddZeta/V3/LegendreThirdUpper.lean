module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreThirdRank
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreThirdUpper · v3.0.0

An unconditional bound for mixed lists. The ordinary coordinates
use true rational ranks, while all observed unordered pole labels remain.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms.Abel Beta Cardinal

namespace Third

variable {I A L : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    {B : IntermediateField ℚ ℂ} {D : Samples J}

/-- A common field with two labelled families adjoined. -/
theorem join (B : IntermediateField ℚ ℂ) (v : A → ℂ) (w : L → ℂ) :
    generated B (Sum.elim v w) = generated B v ⊔ generated B w := by
  have he : Set.range (Sum.elim v w) = Set.range v ∪ Set.range w := by
    ext a
    constructor
    · rintro ⟨i|j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      exact Or.inr ⟨j,rfl⟩
    rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr j,rfl⟩
  unfold generated
  rw [he,IntermediateField.adjoin_union]

/-- Reduce only the ordinary paths to a basis. Every observed unordered
pair is retained, even when its endpoints are dependent. -/
def withBasis (s : D.Selection) (g : A → ℂ) (T : Set (Pair J)) :
    (Ordinary (fun i => s.S i) ⊕ A) ⊕ T → ℂ :=
  Sum.elim ((D.restrict s.S).core g) (fun p : T => value D (upper p))

/-- Field equality for arbitrary selections without any point independence
assumption. There is no substitution of basis indices in a pole slot. -/
theorem basis_field (s : D.Selection) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) (g : A → ℂ) (b : L → Square J) :
    generated B (table D g b) = generated B (withBasis s g (Set.range (forget ∘ b))) := by
  let T := Set.range (forget ∘ b)
  have he : Set.range (forget ∘ (fun p : T => upper p.val)) = T := by
    ext p
    constructor
    · rintro ⟨r,rfl⟩
      rw [Function.comp_apply,forget_upper]
      exact r.property
    intro hp
    exact ⟨⟨p,hp⟩,forget_upper _⟩
  have hu := field D hB hT g (fun p : T => upper p.val)
  rw [he] at hu
  rw [field D hB hT]
  change generated B (reduced D g T) = generated B (withBasis s g T)
  rw [← hu,table,withBasis,join,join,s.field hB hT]
  rfl

variable [Fintype I] [∀ i, Fintype (J i)] [Finite A]

/-- Unconditional upper bound using the ordinary ranks. Every observed
unordered pair contributes at most one more coordinate. -/
theorem upper_bound (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B) (g : A → ℂ) (b : L → Square J) :
    Algebra.trdeg B (generated B (table D g b)) ≤
      ↑(Nat.card A + (∑ i, (3 + 2*pointRank (D.hm i) (D.t i))) +
        (Set.range (forget ∘ b)).ncard : ℕ) := by
  rw [basis_field D.select hB hT]
  apply (generated_bound _ _).trans
  rw [mk_sum,D.select.count,← Nat.card_coe_set_eq,← Nat.cast_card,lift_id,lift_id,← Nat.cast_add]

end Third


end OddZeta.V3.Legendre

#lint+ docBlameThm
