module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerOddBlocks
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSelection · v3.0.0

Transcendence degree and independence of an arbitrary array
selection over the field of all compact entries.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {n : ℕ} {D : Type} [LinearOrder D]
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

variable {L : Type}

/-- Distinct orbits represented by an arbitrary list of ordered slots. -/
def represented (b : L → ArrayPole q J) : Set (Orbit q J) := Set.range (canonical ∘ b)

/-- Taking representatives preserves the field once the compact
entries are adjoined. -/
theorem field_selection (H : Ground B q t) (b : L → ArrayPole q J) :
    generated (compactField B q t) (poleValue t ∘ b) =
      generated (compactField B q t) (sublist (value t) (represented b)) := by
  let C := compactField B q t
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨j,rfl⟩
    let F := generated C (sublist (value t) (represented b))
    have h : value t (canonical (b j)) ∈ F :=
      IntermediateField.subset_adjoin C _ ⟨⟨_,j,rfl⟩,rfl⟩
    change poleValue t (b j) ∈ F
    simpa only [sub_add_cancel] using
      F.add_mem (orient_difference H F (b j)) h
  rintro _ ⟨⟨_,j,rfl⟩,rfl⟩
  let F := generated C (poleValue t ∘ b)
  have h : poleValue t (b j) ∈ F := IntermediateField.subset_adjoin C _ ⟨j,rfl⟩
  exact (show value t (canonical (b j)) ∈ F from by
    simpa only [sub_sub_cancel] using F.sub_mem h (orient_difference H F (b j)))

variable [Finite I] [∀ i, Finite (J i)]

/-- Exact selection rule at mixed odd and even levels. Count the
represented inverse-transpose orbits and subtract one for every even
unordered pair, including the diagonals, for which all odd orbits occur. -/
theorem selected_trdeg (H : Ground B q t)
    (hi : AlgebraicIndependent B (LevelMotion.readValues q t)) (b : L → ArrayPole q J) :
    Algebra.trdeg (compactField B q t) (generated (compactField B q t) (poleValue t ∘ b)) =
      ↑((represented b).ncard - (fullBlocks oddBlock (represented b)).ncard : ℕ) := by
  rw [field_selection H b]
  exact (system H hi).rank _

/-- The number of complete blocks cannot exceed the number of observed
orbits, because their distinguished representatives are distinct. -/
theorem full_le (hq : ∀ i, 3 ≤ q i)
    (s : Set (Orbit q J)) : (fullBlocks oddBlock s).ncard ≤ s.ncard := by
  have hu : Function.Injective (missing (J := J) hq) := by
    intro a b h
    apply block_unique a b (missing hq a) (missing_mem hq a)
    rw [h]
    exact missing_mem hq b
  have he : missing hq '' fullBlocks oddBlock s ⊆ s := by
    rintro _ ⟨m,hm,rfl⟩
    exact hm (missing_mem hq m)
  rw [← Set.ncard_image_of_injective _ hu]
  exact Set.ncard_le_ncard he

/-- The corresponding independence test. A finite selection may omit
any odd orbit per even pair, and must avoid counting either orientation
twice. -/
theorem selected_iff [Finite L] (H : Ground B q t)
    (hi : AlgebraicIndependent B (LevelMotion.readValues q t)) (b : L → ArrayPole q J) :
    AlgebraicIndependent (compactField B q t) (poleValue t ∘ b) ↔
      Function.Injective (canonical ∘ b) ∧ fullBlocks oddBlock (represented b) = ∅ := by
  rw [independent_iff_trdeg,selected_trdeg H hi,← Nat.cast_card,Nat.cast_inj]
  constructor
  · intro he
    have hl := full_le H.level (represented b)
    have hc : (represented b).ncard ≤ Nat.card L := by
      rw [represented,← Set.image_univ,← Set.ncard_univ]
      exact Set.ncard_image_le
    have ht : (represented b).ncard = Nat.card L := by omega
    rw [represented,← Set.image_univ,← Set.ncard_univ,Set.ncard_image_iff,Set.injOn_univ] at ht
    exact ⟨ht,(Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)⟩
  rintro ⟨hin,hb⟩
  rw [hb,Set.ncard_empty,Nat.sub_zero,represented,Set.ncard_range_of_injective hin]


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
