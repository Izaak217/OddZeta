module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionPoles

/-! # Isolating each of the retained puncture slots · v3.0.0

A compact vector at one endpoint and its dual at the other
produce exactly the prescribed bracket. When both endpoints agree,
the half-turn contributes twice and is normalized accordingly.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Beta (Slot index)

variable {D K : Type} [LinearOrder D] [Field K] {n : ℕ}

namespace Polarization

variable (P : Polarization K n)

/-- The cross term in the lifted group law of one level. -/
def cross (x y : D → Plane K n) (a : Pole n D) : K :=
  P.ψ (rotate P.ζ (index a.val.2.2) (x a.val.2.1)) (y a.val.1)

/-- Its commutator entry, computed in the order of the two lifts. -/
def shift (x y : D → Plane K n) (a : Pole n D) : K :=
  P.cross x y a - P.cross y x a

/-- The second term in the bracket has the inverse rotation. -/
theorem shift_formula (x y : D → Plane K n) (a : Pole n D) :
    P.shift x y a =
      P.ψ (rotate P.ζ (index a.val.2.2) (x a.val.2.1)) (y a.val.1) +
      P.ψ (rotate P.ζ (index (Beta.opposite a.val.2.2)) (x a.val.1)) (y a.val.2.1) := by
  rw [shift, cross, cross, P.adjoint a.val.2.2 (y a.val.2.1),
    P.skew (y a.val.2.1), sub_neg_eq_add]

/-- A single bracket can isolate any chosen retained entry, including
a self-inverse half-turn on the diagonal in even degree. -/
theorem single [CharZero K] (hn : 3 ≤ n) (a : Pole n D) (t : K) :
    ∃ x y : D → Plane K n, ∀ b : Pole n D, P.shift x y b = if b = a then t else 0 := by
  let c := if a.val.1 = a.val.2.1 ∧ Beta.opposite a.val.2.2 = a.val.2.2 then t/2 else t
  obtain ⟨v,he⟩ := P.prescribe hn (fun r => if r = a.val.2.2 then c else 0)
  let x := fun j : D => if j = a.val.2.1 then (1 : Plane K n) else 0
  let y := fun j : D => if j = a.val.1 then v else 0
  refine ⟨x,y,fun b => ?_⟩
  rw [P.shift_formula]
  by_cases hba : b = a
  · subst b
    rw [show x a.val.2.1 = 1 by simp [x],show y a.val.1 = v by simp [y],
      he _ (a.retained hn),ite_eq_left rfl,ite_eq_left rfl]
    by_cases ha : a.val.1 = a.val.2.1
    · rw [show x a.val.1 = 1 by simp [x,ha],show y a.val.2.1 = v by simp [y,ha],
        he _ (Pole.flipped a a ha ha.symm)]
      by_cases ho : Beta.opposite a.val.2.2 = a.val.2.2
      · simp only [ho,ite_true,c,ha,and_self]
        exact add_halves t
      · simp [ho,c]
    · simp [x,ha,c]
  rw [ite_eq_right hba]
  have hz : P.ψ (rotate P.ζ (index (Beta.opposite b.val.2.2)) (x b.val.1)) (y b.val.2.1) = 0 := by
    by_cases h : b.val.1 = a.val.2.1
    · by_cases k : b.val.2.1 = a.val.1
      · rw [show x b.val.1 = 1 by simp [x,h],show y b.val.2.1 = v by simp [y,k],
          he _ (Pole.flipped a b h k),ite_eq_right (fun e => hba (Pole.reversal a b h k e))]
      · simp [y,k]
    · simp [x,h]
  rw [hz,add_zero]
  by_cases h : b.val.2.1 = a.val.2.1
  · by_cases k : b.val.1 = a.val.1
    · rw [show x b.val.2.1 = 1 by simp [x,h],show y b.val.1 = v by simp [y,k],
        he _ (b.retained hn),ite_eq_right (fun e => hba (Subtype.ext (Prod.ext k (Prod.ext h e))))]
    · simp [y,k]
  · simp [x,h]

end Polarization
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
