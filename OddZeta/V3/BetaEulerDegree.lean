module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSpans
public import OddZeta.V3.BetaMotionRank
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerDegree · v3.0.0

Degree-two reconstruction and exact transcendence degree.
These use the actual full sheet and the same retained readings as the
displacement calculation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

open MvPolynomial

/-- Every observed value is obtained by a polynomial of total degree
at most two in the retained coordinates. -/
theorem degree_two (H : Ground B q t) (u : Sheet q J) :
    ∃ p : MvPolynomial (Affine q J) B, p.totalDegree ≤ 2 ∧
      aeval (readValues q t) p = readAll q t u := by
  let f : MvPolynomial (Affine q J) B →ₐ[B] ℂ := aeval (readValues q t)
  let M := (restrictTotalDegree (Affine q J) B 2).map f.toLinearMap
  suffices h : readAll q t u ∈ M by
    obtain ⟨g,hg,he⟩ := h
    exact ⟨g,(mem_restrictTotalDegree _ _ _).mp hg,he⟩
  apply all_of_list H _ _ u
  · intro c
    exact ⟨C c,(mem_restrictTotalDegree _ _ _).mpr (by rw [totalDegree_C]; decide),
      aeval_C _ c⟩
  rintro (a|v)
  · exact ⟨X a,(mem_restrictTotalDegree _ _ _).mpr (by rw [totalDegree_X]; decide),
      aeval_X _ a⟩
  refine ⟨X (upper v)*X (lower v),(mem_restrictTotalDegree _ _ _).mpr ?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,totalDegree_X])
  change f (X (upper v)*X (lower v)) = _
  rw [map_mul]
  exact congrArg₂ (·*·) (aeval_X _ _) (aeval_X _ _)

/-- The two actual tables generate the same subalgebra. -/
theorem subalgebra_eq (H : Ground B q t) :
    Algebra.adjoin B (Set.range (readAll q t)) =
      Algebra.adjoin B (Set.range (readValues q t)) := by
  apply le_antisymm <;> apply Algebra.adjoin_le
  · rintro _ ⟨u,rfl⟩
    refine recover_algebra (H := H) ?_ ?_ u
    · intro a
      rw [read_retain]
      exact Algebra.subset_adjoin ⟨a,rfl⟩
    intro p hp
    rw [actual_zero hp]
    exact Subalgebra.zero_mem _
  rintro _ ⟨a,rfl⟩
  exact Algebra.subset_adjoin ⟨retain q J a,read_retain a⟩

/-- In particular the two tables generate the same field. -/
theorem field_eq (H : Ground B q t) :
    generated B (readAll q t) = generated B (readValues q t) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨u,rfl⟩
    let F := generated B (readValues q t)
    refine recover_algebra (S := F.toSubalgebra) (H := H) ?_ ?_ u
    · intro a
      rw [read_retain]
      exact IntermediateField.subset_adjoin B _ ⟨a,rfl⟩
    intro p hp
    rw [actual_zero hp]
    exact F.zero_mem
  rintro _ ⟨a,rfl⟩
  exact IntermediateField.subset_adjoin B _ ⟨retain q J a,read_retain a⟩

/-- Transcendence degree of the full array. -/
theorem full_trdeg [Fintype ι] [∀ i, Fintype (J i)]
    (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t)) :
    Algebra.trdeg B (generated B (readAll q t)) =
      ↑(∑ i, (q i-1)/2 * (Fintype.card (J i)^2 + 2 * Fintype.card (J i)) : ℕ) := by
  rw [field_eq H,(independent_iff_trdeg B _).mp h,Cardinal.mk_fintype,card_affine H.level]


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
