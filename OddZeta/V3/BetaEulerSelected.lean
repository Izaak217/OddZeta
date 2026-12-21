module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerPairs
public import OddZeta.V3.BetaMotionContribution
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSelected · v3.0.0

Independence of the original representatives over the entire
compact field, with middle entries included.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {n : ℕ} {D : Type} [LinearOrder D]
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

/-- The actual value at an orbit label. -/
def value (t : ∀ i, J i → ℝ) (r : Orbit q J) : ℂ := poleValue t r.val

/-- Retained compact labels, excluding middle columns at even levels. -/
abbrev CompactList (q : I → ℕ) (J : I → Type) := Σ i, J i × Compact (q i)

/-- Retained pole labels in the lower bound. -/
abbrev PoleList (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  Σ i, LevelMotion.Pole (q i) (J i)

/-- The actual retained compact part. -/
def compact (q : I → ℕ) (t : ∀ i, J i → ℝ) (a : CompactList q J) : ℂ :=
  (Beta.Euler.I a.2.2.val (t a.1 a.2.1):ℂ)

/-- The actual retained pole part. -/
def active (q : I → ℕ) (t : ∀ i, J i → ℝ) (a : PoleList q J) : ℂ :=
  poleValue t ⟨a.1,a.2.val⟩

omit [∀ i, LinearOrder (J i)] in
/-- Adjoining every compact entry gives the same field as adjoining
only the retained ones. -/
theorem same_compact (H : Ground B q t) :
    compactField B q t = generated B (compact q t) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨⟨i,j,a⟩,rfl⟩
    by_cases ha : 2*index a = q i
    · exact (generated B (compact q t)).algebraMap_mem (H.middle i j a ha)
    exact IntermediateField.subset_adjoin B _ ⟨⟨i,j,⟨a,ha⟩⟩,rfl⟩
  rintro _ ⟨⟨i,j,a⟩,rfl⟩
  exact IntermediateField.subset_adjoin B _ ⟨⟨i,j,a.val⟩,rfl⟩

/-- Retained poles remain independent after adjoining the compact
entries, including all elementary middle slots. -/
theorem active_independent (H : Ground B q t)
    (hi : AlgebraicIndependent B (LevelMotion.readValues q t)) :
    AlgebraicIndependent (compactField B q t) (active q t) := by
  have he : Sum.elim (active q t) (compact q t) =
      LevelMotion.readValues q t ∘ Equiv.sumComm (PoleList q J) (CompactList q J) := by
    funext a
    cases a <;> rfl
  have hs : AlgebraicIndependent B (Sum.elim (active q t) (compact q t)) := by
    rw [he]
    exact hi.comp _ (Equiv.sumComm _ _).injective
  rw [same_compact H]
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hs).2

/-- The original survivors give the initial independent list required
for arbitrary exchanges. -/
theorem initial (H : Ground B q t)
    (hi : AlgebraicIndependent B (LevelMotion.readValues q t)) :
    AlgebraicIndependent (compactField B q t)
      (sublist (value t) (remaining (missing (J := J) H.level))) := by
  let f : remaining (missing (J := J) H.level) → PoleList q J := fun r =>
    ⟨r.val.val.1,⟨r.val.val.2,outside_valid H.level r.val r.property⟩⟩
  have hf : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : PoleList q J => (⟨a.1,a.2.val⟩ : ArrayPole q J)) he
  exact (active_independent H hi).comp f hf


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
