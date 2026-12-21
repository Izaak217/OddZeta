module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterCoordinates
public import OddZeta.V3.CharacterFunctorial

/-! # Replacing one conductor block inside the complete family · v3.0.0

All higher characters of conductor dividing the chosen level can be
replaced simultaneously by the circular representatives. The higher
characters of all remaining conductors are retained. The proof uses
equality of generated fields, so it also preserves any extra list
known to be jointly independent with the original block.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset
open scoped Classical

variable {m : ℕ} [NeZero m]

/-- The higher entries of conductors dividing the specified level,
together with every unchanged first-degree coordinate. -/
def before (m : ℕ) [NeZero m] : ListAt m ⊕ Low → ℂ :=
  Sum.elim (fun x => (toIndex x).value) lowValues

/-- The replacement list with the identical first-degree part. -/
def after (m : ℕ) [NeZero m] : (Higher × Half m) ⊕ Low → ℂ :=
  Sum.elim (circular rep) lowValues

/-- A range identity for a list with an unchanged tail. -/
theorem range_elim {A B : Type} (x : A → ℂ) (y : B → ℂ) :
    Set.range (Sum.elim x y) = Set.range y ∪ Set.range x := by
  ext z
  constructor
  · rintro ⟨a|b,rfl⟩
    · exact .inr ⟨a,rfl⟩
    · exact .inl ⟨b,rfl⟩
  · rintro (⟨b,rfl⟩|⟨a,rfl⟩)
    · exact ⟨.inr b,rfl⟩
    · exact ⟨.inl a,rfl⟩

/-- The full change of coordinates preserves the generated field. -/
theorem same_field (hm : (-1 : ZMod m) ≠ 1) :
    IntermediateField.adjoin AlgNumbers (Set.range (before m)) =
    IntermediateField.adjoin AlgNumbers (Set.range (after m)) := by
  rw [before, after, range_elim, range_elim]
  exact all_orders_eq _ tau_mem hm

/-- Independence is preserved when applying the inverse Fourier rows
in every degree simultaneously. -/
theorem change (h : AlgebraicIndependent AlgNumbers (before m)) :
    AlgebraicIndependent AlgNumbers (after m) := by
  rw [before, AlgebraicIndependent.sumElim_iff,
    ← IntermediateField.algebraicIndependent_adjoin_iff] at h
  rw [after, AlgebraicIndependent.sumElim_iff,
    ← IntermediateField.algebraicIndependent_adjoin_iff]
  refine ⟨h.1, ?_⟩
  apply algebraicIndependent_of_finite_type
  intro t ht
  let s := ht.toFinset.image Prod.fst
  let e : t → Σ _ : s, Half m := fun x =>
    ⟨⟨x.val.1, mem_image_of_mem _ (ht.mem_toFinset.mpr x.property)⟩, x.val.2⟩
  have he : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun u : Σ _ : s, Half m => (u.1.val, u.2)) hxy)
  exact (finite_circular rep Subtype.val_injective rep_ne s h.2).comp e he

/-- Every additional independent family, including higher coordinates
of other conductors, survives the complete affine substitution. -/
theorem change_with {I : Type} (x : I → ℂ) (hm : (-1 : ZMod m) ≠ 1)
    (h : AlgebraicIndependent AlgNumbers (Sum.elim x (before m))) :
    AlgebraicIndependent AlgNumbers (Sum.elim x (after m)) := by
  rw [AlgebraicIndependent.sumElim_iff,
    ← IntermediateField.algebraicIndependent_adjoin_iff] at h ⊢
  refine ⟨change h.1, ?_⟩
  rw [← same_field hm]
  exact h.2

/-- All remaining higher primitive indices, regardless of parity of the order. -/
abbrev Other (m : ℕ) := {i : Index // 1 < i.j ∧ ¬ i.f ∣ m}

/-- The higher values outside the chosen conductor block. -/
def others (i : Other m) : ℂ := i.val.value

/-- Insertion of all remaining indices into the original enumeration. -/
def otherIndex (i : Other m) : Option (Nat.Primes ⊕ Index) := some (.inr i.val)

/-- No omitted conductor occurs in the chosen enumeration. -/
theorem other_ne (i : Other m) (x : ListAt m ⊕ Low) :
    otherIndex i ≠ insertList m x := by
  rcases x with y | (_ | (p | j))
  · intro he
    have hi : i.val = toIndex y := Sum.inr.inj (Option.some.inj he)
    apply i.property.2
    rw [hi]
    exact y.2.val.conductor_dvd_level
  · simp [otherIndex, insertList, includeFirst]
  · simp [otherIndex, insertList, includeFirst]
  · intro he
    have hi : i.val = j.val := Sum.inr.inj (Option.some.inj he)
    exact i.property.1.ne' ((congrArg Index.j hi).trans j.property)

/-- No duplication of any weight, conjugate, conductor or logarithmic coordinate. -/
theorem complete_injective (m : ℕ) [NeZero m] :
    Function.Injective (Sum.elim (otherIndex (m := m)) (insertList m)) := by
  rintro (i|x) (j|y) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj (Option.some.inj h)))
  · exact (other_ne i y h).elim
  · exact (other_ne j x h.symm).elim
  · exact congrArg Sum.inr (insertList_injective h)

/-- The joint character theorem with exactly the indicated higher block
replaced, retaining every other conductor and every first-order entry. -/
theorem joint_replaced (hm : (-1 : ZMod m) ≠ 1)
    (D : ∀ s, OrdinaryInput s) (test : ∀ s, (D s).rows.FixedLine) :
    AlgebraicIndependent AlgNumbers (Sum.elim (others (m := m)) (after m)) := by
  apply change_with _ hm
  convert (joint_functorial D test).comp _ (complete_injective m) using 1
  funext x
  rcases x with i | (j|l) <;> rfl

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

