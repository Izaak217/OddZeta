module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

For the full square every logarithm can be recovered by the first
elimination alone. This yields the point-rank formula with the common
logarithmic quotient counted exactly once.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s} {H : Submodule AlgNumbers ℂ}
    {B E : IntermediateField ℚ ℂ}

/-- The unreflected identity recovers each logarithm separately. -/
theorem Differential.log_mem (g : Differential s) (h : Ground D B) (p : Square J) :
    g.L p ∈ generated B (T D) := by
  obtain ⟨i,j,k⟩ := p
  let F := generated B (T D)
  have ht (q) : T D q ∈ F := IntermediateField.subset_adjoin B _ ⟨q,rfl⟩
  have hm : T D ⟨i,j,k⟩ - (∑ b : Fiber s i, (coord s i k b:ℂ) * T D ⟨i,j,b⟩) ∈ F :=
    F.sub_mem (ht _) (F.sum_mem fun _ _ => F.mul_mem (SubfieldClass.ratCast_mem _ _) (ht _))
  have hn : T D ⟨i,j,k⟩ - (∑ b : Fiber s i, (coord s i k b:ℂ) * T D ⟨i,j,b⟩) -
      g.L ⟨i,j,k⟩ ∈ F := F.algebraMap_mem (⟨_,g.once h i j k⟩ : B)
  change g.L ⟨i,j,k⟩ ∈ F
  simpa only [sub_sub_cancel] using F.sub_mem hm hn

variable [∀ i, LinearOrder (J i)] [Fintype I]

/-- The full table generates the entire normalized triangle and the
complementary logarithms, with no comparison hypothesis. -/
theorem Complement.full_field (c : Complement g H) (h : Ground D B)
    (hH : ∀ x ∈ H, x ∈ B) :
    generated B (value D) = generated B (generators s c.w) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion h.alg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  have hv : generated B (value D) = generated B (T D) := h.field id
  rw [hv]
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · let F := generated B (generators s c.w)
    obtain ⟨k,hk⟩ := c.read_eq h hH id
    rintro _ ⟨p,rfl⟩
    change (T D ∘ id) p ∈ F
    rw [hk,AbelianRank.read,AbelianRank.pair]
    apply F.add_mem (F.algebraMap_mem _)
    apply F.sum_mem
    intro a _
    rw [Algebra.smul_def]
    exact F.mul_mem (F.algebraMap_mem _) (IntermediateField.subset_adjoin B _ ⟨a,rfl⟩)
  rintro _ ⟨a|a,rfl⟩
  · let u : Square (Fiber s) := upper a
    exact IntermediateField.subset_adjoin B (Set.range (T D))
      ⟨⟨u.1,u.2.1.val,u.2.2.val⟩,rfl⟩
  exact g.log_mem h (c.pick a)

omit [∀ i, LinearOrder (J i)] in
/-- Number of columns is the sum of triangular point ranks plus one
joint dimension of logarithmic classes. -/
theorem Complement.count (c : Complement g H) :
    Cardinal.mk (Pair (Fiber s) ⊕ c.W) =
      ↑((∑ i, Nat.choose (pointRank (D.hm i) (D.t i) + 1) 2) +
        Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (H.mkQ ∘ g.L)))) := by
  rw [← c.spans,finrank_span_eq_card c.independent]
  simp only [Cardinal.mk_fintype,Fintype.card_sum,Pair,Fintype.card_sigma,Sym2.card,
    ← s.size,Nat.card_eq_fintype_card,Fiber]

variable {G K : Type} [Group G] [Field K] {R : RowTheory G K}

/-- The full-square increment, for arbitrary point ranks and a shared
old space of logarithms. Repetitions and empty basis sets are allowed. -/
theorem Complement.full (c : Complement g H) (t : Tests s E c.w)
    (hE : algebraicClosure ℚ ℂ ≤ E) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    (hH : ∀ x ∈ H, x ∈ E) (test : R.FixedLine) (present : RowExpansion R E c.w c.move) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D)) =
      ↑((∑ i, Nat.choose (pointRank (D.hm i) (D.t i) + 1) 2) +
        Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (H.mkQ ∘ g.L)))) := by
  rw [c.full_field (ground D hE hT) (fun x hx => early_le E D (hH x hx)),← c.count]
  exact (independent_iff_trdeg _ _).mp (t.joint hE hT (c.kummer test present))

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
