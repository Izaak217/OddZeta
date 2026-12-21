module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionPolarization

/-! # Opposite rotations on a retained diagonal · v3.0.0

The consecutive list contains both rotations of every retained
diagonal pair. The only way that both can be retained on that
diagonal is at the half-turn, where the bracket doubles one
coordinate.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Beta (Slot index)

variable {D : Type} [LinearOrder D] {n : ℕ}

namespace Pole

/-- Ordered endpoints of a retained pole label. -/
theorem ordered (a : Pole n D) : a.val.1 ≤ a.val.2.1 :=
  a.property.elim (fun h => h.1.le) (fun h => h.1.le)

/-- Diagonal labels belong to the specified inner interval. -/
theorem diagonal (a : Pole n D) (ha : a.val.1 = a.val.2.1) : inner a.val.2.2 :=
  (a.property.resolve_left (fun h => h.1.ne ha)).2

/-- The off-diagonal list contains every selected diagonal power too. -/
theorem retained (a : Pole n D) (hn : 3 ≤ n) : outer a.val.2.2 := by
  rcases a.property with ⟨_,h⟩|⟨_,⟨ho,_⟩|⟨_,hl,_⟩⟩
  · exact h
  · exact Or.inl ho
  · exact Or.inr (by omega)

/-- On the diagonal the opposite power also belongs to the consecutive list. -/
theorem flipped (a b : Pole n D) (h : b.val.1 = a.val.2.1) (k : b.val.2.1 = a.val.1) :
    outer (Beta.opposite b.val.2.2) := by
  have hb := ordered b
  rw [h,k] at hb
  have he := le_antisymm (ordered a) hb
  rcases diagonal b (by rw [h,k,he]) with ⟨ho,_⟩|⟨_,_,hl⟩
  · exact Or.inl ho
  · have hh := Beta.index_opposite b.val.2.2
    exact Or.inr (by omega)

/-- Among retained labels a transposed inverse can only be the label itself. -/
theorem reversal (a b : Pole n D) (h : b.val.1 = a.val.2.1) (k : b.val.2.1 = a.val.1)
    (e : Beta.opposite b.val.2.2 = a.val.2.2) : b = a := by
  have hb := ordered b
  rw [h,k] at hb
  have he := le_antisymm (ordered a) hb
  have hi := Beta.index_opposite b.val.2.2
  rw [e] at hi
  refine Subtype.ext (Prod.ext (h.trans he.symm) (Prod.ext (k.trans he) (index_inj ?_)))
  have ha := diagonal a he
  have hd := diagonal b (by rw [h,k,he])
  rcases ha with ⟨ho,hl⟩|⟨he,hl,_⟩ <;> rcases hd with ⟨ho',hr⟩|⟨he',hr,_⟩
  · omega
  · exact (Nat.not_odd_iff_even.mpr he' ho).elim
  · exact (Nat.not_odd_iff_even.mpr he ho').elim
  · omega

end Pole
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
