module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeTower
public import OddZeta.V3.LerchProducts

/-! # Finite tests for a possibly infinite logarithmic tower, v3.0.8 -/

@[expose] public section
noncomputable section
namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive Beta
open scoped Classical

/-- Adjoin the actual observations without taking their algebraic closure. -/
abbrev extendBy (E : IntermediateField ℚ ℂ) {I : Type} (v : I → ℂ) :=
  IntermediateField.adjoin ℚ ((E : Set ℂ) ∪ Set.range v)

/-- Coefficient field for testing independence after preloading logarithms. -/
abbrev logs (E : IntermediateField ℚ ℂ) :=
  (generated E reading).restrictScalars ℚ

variable {E : IntermediateField ℚ ℂ} {I : Type} {v : I → ℂ}

/-- Transfer only finite lists, selected before adding logarithms. -/
def Retains (E : IntermediateField ℚ ℂ) {I : Type} (v : I → ℂ) : Prop :=
  ∀ (J : Type) [Fintype J] (b : J → I), AlgebraicIndependent E (v ∘ b) →
    AlgebraicIndependent (logs E) (v ∘ b)

/-- A maximal family over the smaller field already controls all omitted
observations there. No global rank comparison of infinite cardinals is used. -/
theorem Tower.extendByValues (prev : Tower E) (test : Retains E v) :
    Tower (extendBy E v) := by
  have empty : AlgebraicIndepOn E id (∅ : Set ℂ) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap E ℂ).injective
  obtain ⟨s,_,hs⟩ := exists_maximal_algebraicIndependent ∅ (Set.range v)
    (Set.empty_subset _) empty
  have free : AlgebraicIndependent E ((↑) : s → ℂ) := hs.1.1
  refine Tower.step prev (fun _ hz => IntermediateField.subset_adjoin ℚ _ (.inl hz))
    ((↑) : s → ℂ) ?_ ?_
  · change AlgebraicIndependent (logs E) ((↑) : s → ℂ)
    apply algebraicIndependent_of_finite
    intro t ht hfin
    let := hfin.fintype
    choose b hb using fun j : t => hs.1.2 (ht j.property)
    have eq : v ∘ b = ((↑) : t → ℂ) := funext hb
    rw [← eq]
    exact test t b (eq.symm ▸ free.mono ht)
  · let K := generated E ((↑) : s → ℂ)
    let L := (algebraicClosure K ℂ).restrictScalars ℚ
    have hle : extendBy E v ≤ L := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro z (hz|hz)
      · have hm : z ∈ K := K.algebraMap_mem (⟨z,hz⟩ : E)
        exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨z,hm⟩ : K))
      apply mem_algebraicClosure_iff.mpr
      by_contra hn
      have ht : Transcendental (Algebra.adjoin E (id '' s)) (id z) := by
        rw [Set.image_id, ← IntermediateField.transcendental_adjoin_iff]
        have hs' : Set.range ((↑) : s → ℂ) = s := by ext; simp
        rw [← hs']
        exact hn
      have hz' : z ∈ s :=
        hs.2 ⟨hs.1.1.insert ht,Set.insert_subset hz hs.1.2⟩
          (Set.subset_insert z s) (Set.mem_insert z s)
      have hm : z ∈ K := IntermediateField.subset_adjoin E _ ⟨⟨z,hz'⟩,rfl⟩
      exact hn (isAlgebraic_algebraMap (⟨z,hm⟩ : K))
    exact fun z hz => mem_algebraicClosure_iff.mp (hle hz)

/-- Algebraic closure adds no logarithmic directions. -/
theorem Tower.close (prev : Tower E) : Tower ((algebraicClosure E ℂ).restrictScalars ℚ) := by
  refine Tower.step prev (fun _ hz => (algebraicClosure E ℂ).algebraMap_mem (⟨_,hz⟩ : E))
    (fun _ : Empty => (0 : ℂ))
    (algebraicIndependent_empty_type_iff.mpr (algebraMap (generated E reading) ℂ).injective) ?_
  intro z hz
  exact (mem_algebraicClosure_iff.mp (show z ∈ algebraicClosure E ℂ from hz)).tower_top
    (generated E (fun _ : Empty => (0 : ℂ)))

/-- Finite product presentations for a list. The earlier observations may
generate a subfield with algebraic remainder, as happens at the Gamma step. -/
def RowTests (E : IntermediateField ℚ ℂ) {J : Type} [Fintype J] (z : J → ℂ) : Prop :=
  ∃ (A : Type) (old : A → ℂ),
    (∀ x ∈ logs E, IsAlgebraic (generated AlgNumbers old) x) ∧
    ∀ (s : Finset A) (n : ℕ) (y : J → ℕ),
      Products.Checked (Products.joint old s z)
        (fun _ : Unit => Products.joint old s (fun j => (y j : ℂ))) n

/-- The product tests imply independence over the logarithmically enlarged field. -/
theorem RowTests.free {J : Type} [Fintype J] {z : J → ℂ} (t : RowTests E z) :
    AlgebraicIndependent (logs E) z := by
  obtain ⟨A,old,ha,h⟩ := t
  let K := generated AlgNumbers old
  have hi : AlgebraicIndependent K z := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    obtain ⟨s,q,d,hd,he⟩ := Symbols.finite_clear (old := old) (fun a : K => a.property) p
    have hz : MvPolynomial.aeval (Products.joint old s z) q = 0 :=
      (he z).trans (by rw [hp,mul_zero])
    apply MvPolynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    choose y hy using fun j => hx j (Set.mem_univ j)
    have eq : x = fun j => (y j : ℂ) := (funext hy).symm
    rw [MvPolynomial.eval_map,map_zero,map_zero,eq]
    change MvPolynomial.aeval (fun j => (y j : ℂ)) p = 0
    refine (mul_eq_zero.mp ?_).resolve_left hd
    rw [← he]
    exact (h s q.totalDegree y).propagate q hz ()
  let U := (algebraicClosure K ℂ).restrictScalars ℚ
  have hle : logs E ≤ U := fun _ hx => mem_algebraicClosure_iff.mpr (ha _ hx)
  let : Algebra (logs E) U := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (logs E) U ℂ := .of_algebraMap_eq fun _ => rfl
  have hu : AlgebraicIndependent U z := hi.algebraicClosure
  exact hu.restrictScalars (algebraMap (logs E) U).injective

/-- Principal logarithms on the full algebraic multiplicative group. -/
def principal (u : AlgNumbersˣ) : ℂ := Complex.log (u.val : ℂ)

/-- The field of tensor readings is exactly the field obtained by adjoining
all principal logarithms. The branch discrepancy is a rational Tate term. -/
theorem logs_eq (h : Tower E) : logs E = extendBy E principal := by
  have aux : ∀ z : ℂ, z ∈ AlgNumbers → z ≠ 0 →
        reading (bracket z) ∈ extendBy E principal := by
      intro z ha hn
      let u : AlgNumbersˣ := Units.mk0 (⟨z,ha⟩ : AlgNumbers)
        (fun hz => hn (congrArg Subtype.val hz))
      rw [read_bracket ha hn]
      exact (extendBy E principal).sub_mem
        (IntermediateField.subset_adjoin ℚ _ (.inr ⟨u,rfl⟩))
        (IntermediateField.subset_adjoin ℚ _ (.inl
          (E.mul_mem (SubfieldClass.ratCast_mem E _) h.tate)))
  rw [logs,generated,IntermediateField.restrictScalars_adjoin]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz | ⟨x,rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (.inl hz)
    let F := extendBy E principal
    have hs : embed x ∈ Submodule.span AlgNumbers (Set.range bracketTensor) :=
      embed_range ▸ (show embed x ∈ LinearMap.range embed from ⟨x,rfl⟩)
    change Abelian.canonical.log (embed x) ∈ F
    generalize embed x = y at hs ⊢
    induction hs using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨z,rfl⟩ := hv
      rw [← embed_bracket]
      change reading (bracket z) ∈ F
      by_cases hz : z ∈ AlgNumbers ∧ z ≠ 0
      · exact aux z hz.1 hz.2
      rw [bracket,dite_eq_right hz,map_zero]
      exact F.zero_mem
    | zero => rw [map_zero]; exact F.zero_mem
    | add _ _ _ _ ih ik => rw [map_add]; exact F.add_mem ih ik
    | smul a _ _ ih =>
      rw [map_smul,Algebra.smul_def]
      exact F.mul_mem (IntermediateField.subset_adjoin ℚ _ (.inl (h.alg a.property))) ih
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (hz | ⟨u,rfl⟩)
  · exact IntermediateField.subset_adjoin ℚ _ (.inl hz)
  let L := extendBy E reading
  have hu : reading (bracket u.val) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (.inr ⟨_,rfl⟩)
  rw [read_bracket u.val.property (by exact_mod_cast u.ne_zero)] at hu
  have ht : (Abelian.turns u.val : ℂ) * tau ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (.inl
      (E.mul_mem (SubfieldClass.ratCast_mem E _) h.tate))
  change Complex.log (u.val : ℂ) ∈ L
  simpa only [sub_add_cancel] using L.add_mem hu ht

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
