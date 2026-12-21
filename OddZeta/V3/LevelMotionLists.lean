module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionCompact

/-! # Parameterizations of the retained pole powers · v3.0.0

At distinct endpoints take the consecutive list starting at one or
two. On the diagonal take the genus-sized interval starting at one
or at the half-level.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta (Slot index index_bounds)

variable {n : ℕ}

/-- Off-diagonal exponents in increasing order. -/
def outerLabel (hn : 3 ≤ n) (a : Fin (2*genus n)) : Slot n :=
  ⟨start n + a.val - 1,by have h := outer_bounds hn; omega⟩

/-- The positive exponent of an off-diagonal label. -/
theorem index_outer (hn : 3 ≤ n) (a : Fin (2*genus n)) :
    index (outerLabel hn a) = start n + a.val := by
  have h := outer_bounds hn
  unfold outerLabel index
  simp only
  omega

/-- Diagonal exponents in increasing order. -/
def innerLabel (hn : 3 ≤ n) (a : Fin (genus n)) : Slot n :=
  ⟨middle n + a.val - 1,by have h := inner_bounds hn; omega⟩

/-- The positive exponent of a diagonal label. -/
theorem index_inner (hn : 3 ≤ n) (a : Fin (genus n)) :
    index (innerLabel hn a) = middle n + a.val := by
  have h := inner_bounds hn
  unfold innerLabel index
  simp only
  omega

/-- A nonzero label is determined by its positive exponent. -/
theorem index_inj : Function.Injective (@index n) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

/-- The off-diagonal interval parametrizes precisely all retained labels. -/
def outerEquiv (hn : 3 ≤ n) : Fin (2*genus n) ≃ {r : Slot n // outer r} where
  toFun a := ⟨outerLabel hn a,(outer_iff hn _).mpr (by rw [index_outer]; omega)⟩
  invFun r := ⟨index r.val - start n,by have h := (outer_iff hn _).mp r.property; omega⟩
  left_inv a := by
    apply Fin.ext
    change index (outerLabel hn a) - start n = a.val
    rw [index_outer]
    omega
  right_inv r := by
    apply Subtype.ext
    apply index_inj
    dsimp only
    have h := (outer_iff hn _).mp r.property
    rw [index_outer]
    simp only
    omega

/-- The diagonal interval parametrizes precisely all retained labels. -/
def innerEquiv (hn : 3 ≤ n) : Fin (genus n) ≃ {r : Slot n // inner r} where
  toFun a := ⟨innerLabel hn a,(inner_iff _).mpr (by rw [index_inner]; omega)⟩
  invFun r := ⟨index r.val - middle n,by have h := (inner_iff _).mp r.property; omega⟩
  left_inv a := by
    apply Fin.ext
    change index (innerLabel hn a) - middle n = a.val
    rw [index_inner]
    omega
  right_inv r := by
    apply Subtype.ext
    apply index_inj
    dsimp only
    have h := (inner_iff _).mp r.property
    rw [index_inner]
    simp only
    omega

end OddZeta.V3.LevelMotion

#lint+ docBlameThm
