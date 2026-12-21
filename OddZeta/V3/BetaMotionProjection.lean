module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionCompact
public import OddZeta.V3.BetaMotionNorm
import Mathlib.Tactic.Ring

/-! # Transport of division points by a primitive projection · v3.0.0

Project the actual roots for P − Q by an integral morphism, including
the chosen integer used to remove the torsion base point and clear
the primitive projector. This gives every finite-level marking in
the target and identifies the scalar and the change of origin in
the compact comparison.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open TateModule (embed)

variable {Γ K D L : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] {n : ℕ}
    {P : Polarization K n} {p : Γ → D → Plane K n}

/-- Projection of one compact point to its primitive factor by a
morphism compatible with the indicated norm and torsion markings. -/
structure Projection (M : Compact Γ P p) (A : Primitive Γ K L)
    (j : D) (l : L) (r : Slot n) (i : Fin A.n) where
  /-- The geometric projection on Jacobians after clearing denominators. -/
  φ : M.T.A →+ A.T.A
  /-- The projection is defined over the chosen field. -/
  equiv : ∀ g y, A.T.τ g (φ y) = φ (M.T.τ g y)
  /-- It sends the actual endpoint difference to this projected point. -/
  point : φ (M.point j).val = (A.point l).val
  /-- The pushforward on integral Tate vectors. -/
  lattice : (Slot n → ℤ_[2]) → Fin A.n → ℤ_[2]
  /-- Compatibility on each marked torsion group. -/
  deck : ∀ a v, φ (M.T.deck a v) = A.T.deck a (lattice v)
  /-- The norm and pullback on split compact homology. -/
  N : NormRow P M.B.χ r i (A.B.χ i)
  /-- Agreement of the marked integral and split projections. -/
  marked : ∀ v, A.B.e (embed K (lattice v)) = N.push (M.B.e (embed K v))

namespace Projection

variable {M : Compact Γ P p} {A : Primitive Γ K L} {j : D} {l : L}
    {r : Slot n} {i : Fin A.n} (C : Projection M A j l r i)

/-- A projected division coordinate. -/
def z (g : Γ) : Fin A.n → ℤ_[2] := C.lattice (M.z g j)

/-- Every such coordinate is obtained by applying the projection to
the actual root used for that endpoint at the source. -/
theorem lift (a : ℕ) : ∃ v : A.T.A, (2^a : ℕ) • v = (A.point l).val ∧
    ∀ g : Γ, A.T.τ g v = A.T.deck a (C.z g) + v := by
  obtain ⟨x,hx,he⟩ := M.lifts a j
  refine ⟨C.φ x,?_,?_⟩
  · rw [← map_nsmul,hx,C.point]
  · intro g
    rw [C.equiv,he,map_add,C.deck]
    rfl

/-- The comparison scalar and the correction for the given origin. -/
theorem read (g : Γ) :
    A.B.e (embed K (C.z g)) i = C.N.scale * p g j r +
      ((A.B.χ i g : K)-1) * (-(C.N.scale * M.shift j r)) := by
  rw [z,C.marked,C.N.formula,M.read,DFunLike.congr_fun C.N.same g]
  ring

end Projection
end OddZeta.V3.Beta

#lint+ docBlameThm
