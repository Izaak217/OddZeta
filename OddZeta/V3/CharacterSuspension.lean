module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterStalk
public import OddZeta.V3.CharacterKunneth
public import OddZeta.V3.CharacterFaceComplex

/-! # The suspension isomorphism of selected cohomology · v3.0.0

The two selected comparisons and Künneth projection give the isomorphism
in (10). The locality input on a cone is the usual Leray filtration:
a natural endomorphism vanishing on cofinal neighborhoods in every
local degree acts by zero on the associated graded. This uses the
stalk description for direct images, functoriality of the spectral
sequence, and passage to subquotients. The construction here deduces
the local vanishing, global vanishing, and both comparison bijections.
The Tate line of the top torus factor uses all labels in order.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {n : ℕ} {z : ℂ} {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Local groups in every degree on a cofinal family of disks. -/
abbrev Neighborhoods (z : ℂ) (n : ℕ) (K : Type) [Field K] :=
  ∀ (t : Base z n) (P : Patch z (atFace t) (center t)), ℤ → P.Consecutive K

/-- Local cohomology of one of the two mapping cones. -/
abbrev ConeGroups (z : ℂ) (n : ℕ) (K : Type) [Field K] :=
  ∀ (t : Base z n), Patch z (atFace t) (center t) → ℤ → ActionSpace (Label n) K

/-- The groups of the first comparison cone on the local patches. -/
def forgetGroups (U : Neighborhoods z n K) : ConeGroups z n K :=
  fun t P q => (U t P q).forget.middle

/-- The groups of the second comparison cone on the same patches. -/
def restrictGroups (U : Neighborhoods z n K) : ConeGroups z n K :=
  fun t P q => (U t P q).restrict.middle

/-- Zero pullback on arbitrarily small neighborhoods in every degree. -/
def LocalZero (G : ConeGroups z n K) (l : List (Label n)) : Prop :=
  ∀ (t : Base z n) (δ : ℝ), 0 < δ → ∃ P : Patch z (atFace t) (center t),
    P.r ≤ δ ∧ ∀ q, (G t P q).op.select l = 0

/-- Every local degree of both cones vanishes after applying the projector. -/
theorem neighborhoods_zero (U : Neighborhoods z n K) (l : List (Label n))
    (hl : ∀ i, i ∈ l) : LocalZero (forgetGroups U) l ∧ LocalZero (restrictGroups U) l := by
  constructor
  · intro t δ hδ
    obtain ⟨P,hP⟩ := patch_exists t hδ
    exact ⟨P,hP,fun q => ((U t P q).vanish l hl).1⟩
  · intro t δ hδ
    obtain ⟨P,hP⟩ := patch_exists t hδ
    exact ⟨P,hP,fun q => ((U t P q).vanish l hl).2⟩

/-- Naturality of the finite Leray filtration of one cone group. -/
structure Leray (G : ConeGroups z n K) (A : ActionSpace (Label n) K) where
  /-- Filtration of the global group in the given total degree. -/
  steps : Steps A
  /-- An endomorphism inducing zero on local cohomology acts by zero on
  each associated graded piece. -/
  natural : ∀ l, LocalZero G l → ∀ i, ∀ x ∈ steps.layer (i+1), A.op.select l x ∈ steps.layer i

/-- Global cohomological sequence and the Leray filtrations in adjacent degrees. -/
structure Global {A B : ActionSpace (Label n) K} (f : Arrow A B) (G : ConeGroups z n K) where
  /-- Cohomology sequence of the cone. -/
  seq : Sequence f
  /-- Filtration before the comparison arrow. -/
  before : Leray G seq.previous
  /-- Filtration after the comparison arrow. -/
  after : Leray G seq.next

/-- Passing from cofinal vanishing to the global isomorphism. -/
theorem Global.bijective {A B : ActionSpace (Label n) K} {f : Arrow A B} {G : ConeGroups z n K}
    (T : Global f G) (l : List (Label n)) (h : LocalZero G l) :
    Function.Bijective (f.star l) :=
  T.seq.bijective l T.before.steps T.after.steps (T.before.natural l h) (T.after.natural l h)

/-- Fixed order of all face labels. -/
def labels (n : ℕ) : List (Label n) := (Finset.univ : Finset (Label n)).toList

/-- Every face participates in the projector. -/
theorem mem_labels (b : Label n) : b ∈ labels n := by simp [labels]

/-- The ordinary cohomological data of the suspension before applying
the selector. The final top factor uses the ordered Tate generators. -/
structure Presentation (z : ℂ) (n : ℕ) (K E : Type) [Field K] [AddCommGroup E] [Module K E] where
  /-- Local cohomology at every patch. -/
  neighborhoods : Neighborhoods z n K
  /-- Relative cohomology of the suspension. -/
  rel : ActionSpace (Label n) K
  /-- Absolute cohomology of the smooth suspension. -/
  abs : ActionSpace (Label n) K
  /-- Relative cohomology of its open part. -/
  tor : ActionSpace (Label n) K
  /-- Forget the relative condition. -/
  forget : Arrow rel abs
  /-- Restriction to the open part. -/
  restrict : Arrow rel tor
  /-- Descent for the first comparison sequence. -/
  left : Global forget (forgetGroups neighborhoods)
  /-- Descent for the second comparison sequence. -/
  right : Global restrict (restrictGroups neighborhoods)
  /-- Künneth terms in the indicated total degree. -/
  pieces : Pieces (Label n) K
  /-- Equivariant decomposition under the torus chart. -/
  decompose : Arrow tor pieces.action
  /-- Künneth isomorphism before applying the projector. -/
  kunneth : Function.Bijective decompose.map
  /-- Base cohomology tensored with the top exterior power of the torus. -/
  mark : pieces.V Finset.univ ≃ₗ[K] E

namespace Presentation

variable (T : Presentation z n K E)

/-- Both arrows in (10) are isomorphisms on the selected summands. -/
theorem arrows :
    Function.Bijective (T.forget.star (labels n)) ∧
    Function.Bijective (T.restrict.star (labels n)) := by
  obtain ⟨ha,hb⟩ := neighborhoods_zero T.neighborhoods (labels n) mem_labels
  exact ⟨T.left.bijective _ ha, T.right.bijective _ hb⟩

/-- The absolute selected summand of the smooth suspension is
identified with the relative group of the original pair. -/
def comparison : (T.abs.op.select (labels n)).range ≃ₗ[K] E :=
  (LinearEquiv.ofBijective _ T.arrows.1).symm.trans
  ((LinearEquiv.ofBijective _ T.arrows.2).trans
  ((LinearEquiv.ofBijective _ (T.decompose.restrict_bijective (labels n) T.kunneth)).trans
  ((LinearEquiv.ofBijective _ (T.pieces.top_bijective (labels n) mem_labels)).trans T.mark)))

/-- Embedding of the relative group in the absolute smooth cohomology
after removing the common Tate twist from the notation. -/
def inclusion : E →ₗ[K] T.abs.V :=
  (T.abs.op.select (labels n)).range.subtype.comp T.comparison.symm.toLinearMap

/-- No vector is lost in the absolute presentation. -/
theorem injective : Function.Injective T.inclusion :=
  fun _ _ h => T.comparison.symm.injective (Subtype.ext h)

/-- The entire ambient image is the required summand. -/
theorem image : T.inclusion.range = (T.abs.op.select (labels n)).range := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact (T.comparison.symm v).property
  · intro h
    exact ⟨T.comparison ⟨x,h⟩, congrArg Subtype.val (T.comparison.symm_apply_apply _)⟩

end Presentation


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
