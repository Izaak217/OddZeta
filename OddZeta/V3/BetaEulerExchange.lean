module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRank
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerExchange · v3.0.0

Basis exchange on a family of disjoint blocks with independent
initial survivors.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {K M R : Type} [Field K] [Algebra K ℂ]
  {v : R → ℂ} {part : M → Set R}

/-- The entries retaining only the selected orbit labels. -/
def sublist (v : R → ℂ) (s : Set R) (i : s) : ℂ := v i.val

/-- Labels remaining when one pivot per block has been deleted. -/
def remaining (u : M → R) : Set R := (Set.range u)ᶜ

/-- A family of pairwise disjoint blocks with one exchange relation
in each block. Some labels may belong to no block at all. -/
structure Exchange (K : Type) [Field K] [Algebra K ℂ] (v : R → ℂ) (part : M → Set R) where
  /-- Blocks cannot meet. -/
  unique : ∀ m n r, r ∈ part m → r ∈ part n → m = n
  /-- One distinguished missing element per block. -/
  pivot : M → R
  /-- Membership of the distinguished element. -/
  member : ∀ m, pivot m ∈ part m
  /-- Independence of the initially retained list. -/
  independent : AlgebraicIndependent K (sublist v (remaining pivot))
  /-- Solving one entry of a block in terms of all its other entries. -/
  recover : ∀ (F : IntermediateField K ℂ) (m : M) (r : R), r ∈ part m →
    (∀ a ∈ part m, a ≠ r → v a ∈ F) → v r ∈ F

namespace Exchange

variable (D : Exchange K v part) {u : M → R}

/-- Any legal choice of deleted labels is injective. -/
theorem pivot_inj (D : Exchange K v part) (hu : ∀ m, u m ∈ part m) :
    Function.Injective u := fun m n h => D.unique m n (u m) (hu m) (h.symm ▸ hu n)

/-- All other entries from the same block survive. -/
theorem other_mem (D : Exchange K v part) (hu : ∀ m, u m ∈ part m) {m : M} {r : R}
    (hr : r ∈ part m) (hne : r ≠ u m) : r ∈ remaining u := by
  rintro ⟨n,rfl⟩
  exact hne (congrArg u (D.unique _ _ _ (hu n) hr))

/-- Deleting any one per block preserves the generated field. -/
theorem full_field (D : Exchange K v part) (hu : ∀ m, u m ∈ part m) :
    generated K (sublist v (remaining u)) = generated K v := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨r,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨r.val,rfl⟩
  rintro _ ⟨r,rfl⟩
  have hm (a : R) (ha : a ∈ remaining u) : v a ∈ generated K (sublist v (remaining u)) :=
    IntermediateField.subset_adjoin K _ ⟨⟨a,ha⟩,rfl⟩
  by_cases h : r ∈ remaining u
  · exact hm _ h
  obtain ⟨m,rfl⟩ := Classical.byContradiction (show ¬r ∈ Set.range u → False from h)
  exact D.recover _ m _ (hu m) (fun a ha he => hm a (D.other_mem hu ha he))

/-- Every such list of survivors is independent, since each has the
same cardinality and generates the same field. -/
theorem exchange [Finite R] (D : Exchange K v part) (hu : ∀ m, u m ∈ part m) :
    AlgebraicIndependent K (sublist v (remaining u)) := by
  apply (independent_iff_trdeg K _).mpr
  rw [D.full_field hu,← D.full_field D.member,(independent_iff_trdeg K _).mp D.independent,
    ← Nat.cast_card,← Nat.cast_card,Nat.card_coe_set_eq,Nat.card_coe_set_eq,remaining,remaining,
    ncard_compl,ncard_compl,ncard_range_of_injective (D.pivot_inj hu),
    ncard_range_of_injective (D.pivot_inj D.member)]

end Exchange


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
