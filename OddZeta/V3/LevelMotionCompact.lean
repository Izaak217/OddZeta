module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionBounds
public import Mathlib.Data.Fintype.Card

/-! # Non-exceptional compact eigenindices · v3.0.0

They occur in opposite pairs. The first index in each pair is
strictly below the middle, for both parities of the degree.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta (Slot index index_bounds)

variable {n : ℕ}

/-- Compact labels are determined by their positive index. -/
theorem compact_ext {a b : Compact n} (h : index a.val = index b.val) : a = b :=
  Subtype.ext (Fin.ext (Nat.add_right_cancel h))

/-- The lower half of the compact labels. -/
def low (r : Fin (genus n)) : Compact n :=
  ⟨⟨r.val,by have hg : genus n = (n-1)/2 := rfl; omega⟩,by
    change 2 * (r.val + 1) ≠ n
    have hg : genus n = (n-1)/2 := rfl
    omega⟩

/-- Positive index of a lower-half label. -/
theorem index_low (r : Fin (genus n)) : index (low r).val = r.val+1 := rfl

/-- The opposite of a compact label is still compact. -/
def opposite (r : Compact n) : Compact n :=
  ⟨Beta.opposite r.val,by
    have h := Beta.index_opposite r.val
    have hz := r.property
    omega⟩

/-- The two indices sum to the level. -/
theorem index_opposite (r : Compact n) : index (opposite r).val + index r.val = n :=
  Beta.index_opposite _

/-- Taking the opposite twice restores the compact label. -/
theorem opposite_opposite (r : Compact n) : opposite (opposite r) = r := by
  apply compact_ext
  have h := index_opposite r
  have h' := index_opposite (opposite r)
  omega

/-- The compact coordinates are two copies of the genus-sized lower list. -/
def twoHalves (n : ℕ) : (Fin (genus n) ⊕ Fin (genus n)) ≃ Compact n := by
  let f : Fin (genus n) ⊕ Fin (genus n) → Compact n := Sum.elim low (opposite ∘ low)
  apply Equiv.ofBijective f
  constructor
  · rintro (a|a) (b|b) h <;>
      have he := congrArg (fun r : Compact n => index r.val) h <;>
      have ha := index_opposite (low a) <;> have hb := index_opposite (low b) <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,index_low] at he ha hb
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have hg : genus n = (n-1)/2 := rfl; omega
    · have hg : genus n = (n-1)/2 := rfl; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro r
    have hr := index_bounds r.val
    have hz := r.property
    have ho := index_opposite r
    rcases lt_or_gt_of_ne hz with h|h
    · refine ⟨.inl ⟨index r.val-1,by unfold genus; omega⟩,?_⟩
      exact compact_ext (Nat.sub_add_cancel hr.1)
    · refine ⟨.inr ⟨index (opposite r).val-1,by unfold genus; omega⟩,?_⟩
      apply compact_ext
      dsimp only [f,Sum.elim_inr,Function.comp_apply]
      have hh := index_opposite (low (n := n) ⟨index (opposite r).val-1,by unfold genus; omega⟩)
      rw [index_low] at hh
      simp only at hh
      omega

/-- Compact dimension in each parity. -/
theorem card_compact (n : ℕ) : Fintype.card (Compact n) = 2*((n-1)/2) := by
  rw [← Fintype.card_congr (twoHalves n),Fintype.card_sum,Fintype.card_fin,two_mul]
  rfl
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
