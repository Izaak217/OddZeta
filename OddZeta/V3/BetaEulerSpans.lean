module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerReconstruct
public import OddZeta.V3.BetaEulerLabels
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSpans · v3.0.0

The exact span of the ordered table in the quotient by
constants, with no independence assumption.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

variable {M : Submodule B ℂ}

/-- Every complementary product, with either orientation, is one of
the extra entries. -/
theorem product_in_list (i : ι) (j l : J i) (a : Slot (q i)) (ha : 2*index a ≠ q i) :
    ∃ u : Quadratic q J, linearValues q t (.inr u) =
      firstAt (readAll q t) i j (Beta.opposite a) * firstAt (readAll q t) i l a := by
  obtain ⟨r,hr⟩ := (twoHalves (q i)).surjective ⟨a,ha⟩
  rcases r with r|r
  · have he : (low r : Compact (q i)).val = a := congrArg Subtype.val hr
    subst a
    exact ⟨⟨i,j,l,r⟩,rfl⟩
  have he : Beta.opposite (low r).val = a := congrArg Subtype.val hr
  subst a
  rw [opposite_twice,mul_comm]
  exact ⟨⟨i,l,j,r⟩,rfl⟩

/-- The augmented space of linear and quadratic entries contains
the entire observed sheet. -/
theorem all_of_list (H : Ground B q t)
    (hC : ∀ c : B, algebraMap B ℂ c ∈ M)
    (hlin : ∀ u, linearValues q t u ∈ M) (u : Sheet q J) : readAll q t u ∈ M := by
  refine recover_sheet (H := H) hC ?_ ?_ ?_ u
  · intro a
    rw [read_retain]
    exact hlin (.inl a)
  · intro p hp
    rw [actual_zero hp]
    exact M.zero_mem
  intro i j l a ha
  obtain ⟨v,hv⟩ := product_in_list (t := t) i j l a ha
  rw [← hv]
  exact hlin _

/-- Conversely, all the proposed basis entries are recovered linearly
from the full array and constants. -/
theorem list_of_all (H : Ground B q t)
    (hC : ∀ c : B, algebraMap B ℂ c ∈ M)
    (hall : ∀ u, readAll q t u ∈ M) (u : LinearList q J) : linearValues q t u ∈ M := by
  rcases u with a|⟨i,j,l,r⟩
  · simpa only [read_retain] using! hall (retain q J a)
  exact quadratic_mem H hC hall i j l (low r).val (low r).property

/-- Constants as a one-dimensional subspace over the ground field. -/
def constants (B : IntermediateField ℚ ℂ) : Submodule B ℂ :=
  LinearMap.range (Algebra.linearMap B ℂ)

/-- Passage to cosets modulo the coefficient field. -/
def coset (B : IntermediateField ℚ ℂ) : ℂ →ₗ[B] ℂ ⧸ constants B :=
  (constants B).mkQ

/-- Characterization of the kernel of passage to cosets. -/
theorem coset_zero {z : ℂ} :
    coset B z = 0 ↔ ∃ c : B, algebraMap B ℂ c = z :=
  Submodule.Quotient.mk_eq_zero (constants B)

/-- Constants belong to the inverse image of every subspace of the
quotient. -/
theorem constants_comap (M : Submodule B (ℂ ⧸ constants B)) (c : B) :
    algebraMap B ℂ c ∈ M.comap (coset B) := by
  rw [Submodule.mem_comap,coset_zero.mpr (show ∃ d : B,
    algebraMap B ℂ d = algebraMap B ℂ c from ⟨c,rfl⟩)]
  exact M.zero_mem

/-- The two spans modulo constants coincide without any independence
assumption. -/
theorem coset_span (H : Ground B q t) :
    Submodule.span B (Set.range (coset B ∘ readAll q t)) =
      Submodule.span B (Set.range (coset B ∘ linearValues q t)) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨u,rfl⟩
    let M := Submodule.span B (Set.range (coset B ∘ linearValues q t))
    refine all_of_list H (constants_comap M) ?_ u
    intro v
    change coset B (linearValues q t v) ∈ Submodule.span B (Set.range (coset B ∘ linearValues q t))
    exact Submodule.subset_span ⟨v,rfl⟩
  rintro _ ⟨u,rfl⟩
  let M := Submodule.span B (Set.range (coset B ∘ readAll q t))
  refine list_of_all H (constants_comap M) ?_ u
  intro v
  change coset B (readAll q t v) ∈ Submodule.span B (Set.range (coset B ∘ readAll q t))
  exact Submodule.subset_span ⟨v,rfl⟩


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
