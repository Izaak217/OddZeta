module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDenominator

/-! # A rectangle for a finite list of old rational functions · v3.0.0

A common total-degree span enters the rectangular span by splitting
the variables. No algebraic independence is needed for this step.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open scoped Classical
open Period (Powers moments)

variable {U Y B F : Type} [Fintype U] [Fintype Y] [Fintype B]
    [Field F] [Algebra F ℂ]

/-- One rectangle carries every member of a finite list over the old field. -/
theorem choose_rectangle (x : U → ℂ) (y : Y → ℂ) {z : B → ℂ}
    (h : ∀ b, z b ∈ IntermediateField.adjoin F (Set.range (Sum.elim x y))) :
    ∃ N, ∃ d : ℂ, d ≠ 0 ∧ ∃ c : B → Powers U N × Powers Y N → F,
      ∀ b, (∑ i, c b i • (moments N x i.1 * moments N y i.2)) = d * z b := by
  obtain ⟨N,d,hd,he⟩ := common_span _ h
  let v := fun j : Powers U N × Powers Y N => moments N x j.1 * moments N y j.2
  have hs : Set.range (moments N (Sum.elim x y)) ⊆ Set.range v := by
    rintro _ ⟨j,rfl⟩
    exact ⟨splitPower j,(splitMoment x y j).symm⟩
  have hchoose (b : B) : ∃ c : Powers U N × Powers Y N → F,
      (∑ i, c i • v i) = d * z b :=
    (Submodule.mem_span_range_iff_exists_fun F).mp (Submodule.span_mono hs (he b))
  choose c hc using hchoose
  exact ⟨N,d,hd,c,hc⟩

/-- Common denominator witness in the rectangular coordinates. -/
def Cleared (x : U → ℂ) (y : Y → ℂ) (z : B → ℂ)
    {n : ℕ} (a : B → Powers U n × Powers Y n → F) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ b, ∀ fin : Fintype (Powers U n × Powers Y n),
    (∑ j ∈ @Finset.univ _ fin, a b j • (moments n x j.1 * moments n y j.2)) = d * z b

/-- A single finite rectangle suffices after clearing. -/
theorem exists_cleared (x : U → ℂ) (y : Y → ℂ) (z : B → ℂ)
    (h : ∀ b, z b ∈ IntermediateField.adjoin F (Set.range (Sum.elim x y))) :
    ∃ n, ∃ a : B → Powers U n × Powers Y n → F, Cleared x y z a := by
  obtain ⟨n,d,hd,a,ha⟩ := choose_rectangle x y h
  let original : Fintype (Powers U n × Powers Y n) := inferInstance
  refine ⟨n,a,d,hd,fun b fin => ?_⟩
  have he : fin = original := Subsingleton.elim _ _
  rw [he]
  exact ha b
end OddZeta.V3.Symplectic

#lint+ docBlameThm
