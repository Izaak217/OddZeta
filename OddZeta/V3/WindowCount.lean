module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowField
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # A cardinal obstruction to nonlinear recovery · v3.0.0

Only the actual observed values enter this argument. They need not be
independent over the parameter field. Replacing their span by an
algebraic extension is permitted for the rank obstruction alone.
-/

@[expose] public section

namespace OddZeta.V3.WindowField

open IntermediateField Polynomial Set

variable {K L ι κ : Type} [Field K] [Field L] [Algebra K L]

/-- Algebraic recovery cannot raise the rank of the observed set. -/
theorem size {z : ι → L} (hz : AlgebraicIndependent K z) {T : Set L}
    (h : ∀ i, IsAlgebraic (adjoin K T) (z i)) : ENat.card ι ≤ T.encard := by
  classical
  let M := AlgebraicIndependent.matroid K L
  have hi : M.Indep (range z) := hz.to_subtype_range
  have hs : range z ⊆ M.closure T := by
    rw [show M = AlgebraicIndependent.matroid K L from rfl,
        AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (h i)
  rw [← hz.injective.encard_range]
  exact (hi.encard_le_eRk_of_subset hs).trans
    ((M.eRk_closure_eq _).le.trans (M.eRk_le_encard T))

/-- A finite rational reconstruction needs at least one sample per independent target. -/
theorem count [Fintype ι] [Fintype κ] {z : ι → L} (hz : AlgebraicIndependent K z)
    (y : κ → L) (h : ∀ i, z i ∈ adjoin K (range y)) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hi := size hz (T := range y) (fun i =>
    isAlgebraic_algebraMap (⟨z i, h i⟩ : adjoin K (range y)))
  rw [← image_univ] at hi
  have hu := hi.trans (encard_image_le y univ)
  simpa using hu

/-- Pass the remaining samples to the coefficient field. -/
theorem pass {T : Set L} {x : L} :
    adjoin K (insert x T) ≤ ((adjoin K T)⟮x⟯).restrictScalars K := by
  rw [adjoin_le_iff]
  rintro a (rfl|h)
  · exact mem_adjoin_simple_self _ _
  · exact ((adjoin K T)⟮x⟯).algebraMap_mem (⟨a, subset_adjoin K T h⟩ : adjoin K T)

/-- When only one slot remains for a polynomial channel, it has to
be linear. The other samples may involve the parameter in any manner. -/
theorem last_slot {z : ι → L} (hz : AlgebraicIndependent K z) {T : Set L}
    (hT : T.encard < ENat.card ι) {x : L} {p : K[X]}
    (hx : x ∈ adjoin K (insert (aeval x p) T))
    (hr : ∀ i, z i ∈ adjoin K (insert (aeval x p) T)) : p.natDegree = 1 := by
  let E := adjoin K T
  let q := p.map (algebraMap K E)
  have hv : aeval x q = aeval x p := aeval_map_algebraMap ..
  have ht : Transcendental E x := by
    intro ha
    let A := algebraicClosure E L
    have hs : adjoin K (insert (aeval x p) T) ≤ A.restrictScalars K := by
      rw [adjoin_le_iff]
      rintro a (rfl|h)
      · rw [← hv]
        let u : A := ⟨x, mem_algebraicClosure_iff.mpr ha⟩
        have he : (A.val (aeval u q)) = aeval x q := by
          rw [← aeval_algHom_apply]
          rfl
        change aeval x q ∈ A
        rw [← he]
        exact (aeval u q).property
      · exact A.algebraMap_mem (⟨a, subset_adjoin K T h⟩ : E)
    exact hT.not_ge (size hz fun i => mem_algebraicClosure_iff.mp (hs (hr i)))
  have hb : x ∈ E⟮aeval x q⟯ := by
    rw [hv]
    exact pass (K := K) (x := aeval x p) (T := T) hx
  have hq := linear (K := ↥E) ht q hb
  dsimp only [q] at hq
  rwa [natDegree_map] at hq

end OddZeta.V3.WindowField

#lint+ docBlameThm
