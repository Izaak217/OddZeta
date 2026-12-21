module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerExchange
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerChoice · v3.0.0

Exact transcendence degree on arbitrary orbit subsets by a
choice of one omitted entry per block.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {K M R : Type} [Field K] [Algebra K ℂ]
  {v : R → ℂ} {part : M → Set R}

/-- The blocks whose entire orbit list is present. -/
def fullBlocks (part : M → Set R) (s : Set R) : Set M := {m | part m ⊆ s}

namespace Exchange

/-- In each incomplete block leave out a missing label, and otherwise
leave out one selected label. -/
theorem choose (D : Exchange K v part) (s : Set R) :
    ∃ u : M → R, (∀ m, u m ∈ part m) ∧ ∀ m, u m ∈ s ↔ part m ⊆ s := by
  have hex (m : M) : ∃ r ∈ part m, r ∈ s ↔ part m ⊆ s := by
    by_cases h : part m ⊆ s
    · exact ⟨_,D.member m,iff_of_true (h (D.member m)) h⟩
    obtain ⟨r,hr,hs⟩ := Set.not_subset.mp h
    exact ⟨r,hr,iff_of_false hs h⟩
  choose u hu hs using hex
  exact ⟨u,hu,hs⟩

/-- The surviving sublist generates exactly the same field as the
initial arbitrary selection. -/
theorem subfield (D : Exchange K v part) (s : Set R) {u : M → R}
    (hu : ∀ m, u m ∈ part m) (hs : ∀ m, u m ∈ s ↔ part m ⊆ s) :
    generated K (sublist v s) = generated K (sublist v (s \ Set.range u)) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨⟨r,hr⟩,rfl⟩
    have hm (a : R) (ha : a ∈ s) (hb : a ∈ remaining u) :
        v a ∈ generated K (sublist v (s \ Set.range u)) :=
      IntermediateField.subset_adjoin K _ ⟨⟨a,ha,hb⟩,rfl⟩
    change v r ∈ _
    by_cases h : r ∈ Set.range u
    · obtain ⟨m,rfl⟩ := h
      exact D.recover _ m _ (hu m)
        (fun a ha he => hm a ((hs m).mp hr ha) (D.other_mem hu ha he))
    exact hm r hr h
  rintro _ ⟨⟨r,hr,_⟩,rfl⟩
  exact IntermediateField.subset_adjoin K _ ⟨⟨r,hr⟩,rfl⟩

/-- A selected family loses exactly one degree for each block it
contains entirely. -/
theorem rank [Finite R] (D : Exchange K v part) (s : Set R) :
    Algebra.trdeg K (generated K (sublist v s)) =
      ↑(s.ncard - (fullBlocks part s).ncard : ℕ) := by
  obtain ⟨u,hu,hs⟩ := D.choose s
  let f : (s \ Set.range u : Set R) → remaining u := fun a => ⟨a.val,a.property.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun a : remaining u => a.val) he)
  have hi : AlgebraicIndependent K (sublist v (s \ Set.range u)) :=
    (D.exchange hu).comp f hf
  have he : s ∩ Set.range u = u '' fullBlocks part s := by
    ext r
    constructor
    · rintro ⟨hr,m,rfl⟩
      exact ⟨m,(hs m).mp hr,rfl⟩
    rintro ⟨m,hm,rfl⟩
    exact ⟨(hs m).mpr hm,m,rfl⟩
  rw [D.subfield s hu hs,(independent_iff_trdeg K _).mp hi,← Nat.cast_card,Nat.card_coe_set_eq,
    Set.ncard_sdiff'',he,Set.ncard_image_of_injective _ (D.pivot_inj hu)]

end Exchange


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
