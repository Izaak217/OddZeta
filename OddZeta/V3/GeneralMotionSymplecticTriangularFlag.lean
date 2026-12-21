module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticTriangular
public import Mathlib.Data.Finset.Sort

/-! # The filtration of a triangular coefficient action · v3.0.0

A finite linear order yields a descending flag whose successive
quotients carry the original diagonal operators. No assumption of
distinct characters is made.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)
open GeneralMotion (Regular PolynomialMap)
open scoped Classical

variable {Γ K B : Type} [Group Γ] [Field K] {H : Subgroup Γ}
    {r : Γ → B → K} {h g : ℕ}

namespace Triangular

variable [Fintype B] [LinearOrder B] {d : B → Γ → K} (T : CM.Flag r d)

/-- Position in the ordered coefficient basis. -/
def pos (i : B) := ((Fintype.orderIsoFinOfCardEq B rfl).symm i).val

/-- Increase of position reflects the order on the original labels. -/
theorem pos_strict : StrictMono (pos (B := B)) := by
  intro i j h
  exact (Fintype.orderIsoFinOfCardEq B rfl).symm.strictMono h

/-- The subspace with the last n coordinates zero. -/
def step (K B : Type) [Field K] [Fintype B] [LinearOrder B] (n : ℕ) :
    Submodule K (B → K) where
  carrier := {x | ∀ i : B, Fintype.card B ≤ pos i + n → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy := fun i hi => by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' c _ hx := fun i hi => by rw [Pi.smul_apply,hx i hi,smul_zero]

/-- In the first step no coordinates are removed. -/
theorem first : step K B 0 = ⊤ := by
  apply top_unique
  intro x _ i hi
  exact False.elim (not_le.mpr ((Fintype.orderIsoFinOfCardEq B rfl).symm i).isLt hi)

/-- After all labels have been passed the subspace vanishes. -/
theorem last : step K B (Fintype.card B) = ⊥ := by
  apply bot_unique
  intro x hx
  exact funext fun i => hx i (Nat.le_add_left _ _)

/-- The filtration is descending. -/
theorem down : Antitone (step K B) :=
  fun _ _ h _ hx i hi => hx i (hi.trans (Nat.add_le_add_left h _))

/-- On and beyond the last possible nonzero coordinate only the
diagonal term of the action can contribute. -/
theorem entry (s : Γ) {n : ℕ} {x : B → K} (hx : x ∈ step K B n)
    (i : B) (hi : Fintype.card B ≤ pos i + (n+1)) :
    act T s x i = d i s * x i := by
  change (∑ j, T.a s i j * x j) = _
  rw [Finset.sum_eq_single i]
  · rw [T.diagonal]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [T.lower s i j h,zero_mul]
    · have he := pos_strict h
      rw [hx j (by omega),mul_zero]
  · simp

/-- Every original action preserves the filtration. -/
theorem stable (s : Γ) {n : ℕ} {x : B → K} (hx : x ∈ step K B n) :
    act T s x ∈ step K B n := by
  intro i hi
  rw [entry T s hx i (by omega),hx i hi,mul_zero]

/-- On each successive quotient the arithmetic elements commute. -/
theorem abelian (cy : Period.Cyclic H r) (n : ℕ) :
    AbelianStep (action T cy) (AlgHom.id K (End K (B → K))) (step K B n) (step K B (n+1)) := by
  intro s t x hx i hi
  change act T s.val (act T t.val x) i - act T t.val (act T s.val x) i = 0
  rw [entry T s.val (stable T _ hx) i hi,entry T t.val (stable T _ hx) i hi,
    entry T s.val hx i hi,entry T t.val hx i hi,mul_left_comm,sub_self]

end Triangular
end OddZeta.V3.Symplectic

#lint+ docBlameThm
