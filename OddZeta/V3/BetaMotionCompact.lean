module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionBlocks
public import OddZeta.V3.BetaMotionFull
import Mathlib.Tactic.Ring

/-! # Arithmetic marking of a compact beta system · v3.0.0

The compact trajectory is read from a division marking of P − Q.
A choice of splitting of the rational endpoint line contributes a
coboundary. The full crossed relation follows from equivariance
on finite division points, even for unrelated choices of roots.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Elliptic (rationalPoints)
open TateModule (embed)

variable {Γ K D : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] {n : ℕ}

/-- Compact data for every endpoint of one level. -/
structure Compact (Γ : Type) [Group Γ] (P : Polarization K n)
    (p : Γ → D → Plane K n) where
  /-- The actual Jacobian with its torsion markings. -/
  T : TateModule Γ (Slot n)
  /-- The finite markings are complete and faithful. -/
  full : T.Full
  /-- Action of geometric rotation on the Jacobian. -/
  R : Rotation T
  /-- The marked split basis of compact homology. -/
  B : Eigenbasis R (fun r => P.ζ ^ index r)
  /-- The endpoint divisor classes based at Q. -/
  point : D → rationalPoints T.τ
  /-- Integral division readings of the marked endpoint paths. -/
  z : Γ → D → Slot n → ℤ_[2]
  /-- The reading comes from actual geometric division points. -/
  lifts : T.Lifts point z
  /-- The compact shifts of the chosen endpoint sections. -/
  shift : D → Plane K n
  /-- The path projection in these splittings. -/
  read : ∀ g j r, p g j r =
    B.e (embed K (z g j)) r + ((B.χ r g : K) - 1)*shift j r

namespace Compact

variable {P : Polarization K n} {p : Γ → D → Plane K n} (M : Compact Γ P p)

/-- The entire path action is crossed by the designated eigencharacters. -/
theorem crossed (g h : Γ) (j : D) (r : Slot n) :
    p (g*h) j r = p g j r + M.B.χ r g * p h j r := by
  rw [M.read, M.read, M.read, M.T.crossed M.full M.lifts,
    TateModule.embed_add, M.T.embed_lattice, map_add, Pi.add_apply, M.B.action,
    map_mul, Units.val_mul]
  ring

/-- The pure kernel acts trivially on the original extended module. -/
theorem fixed {g : Γ} (hg : ∀ r, M.B.χ r g = 1) (v : Plane K n) :
    M.T.act K g v = v := by
  apply M.B.e.injective
  funext r
  rw [M.B.action,hg,Units.val_one,one_mul]

/-- The compact readings on this kernel have no splitting ambiguity. -/
theorem kernel {g : Γ} (hg : ∀ r, M.B.χ r g = 1) (j : D) :
    p g j = M.B.e (embed K (M.z g j)) := by
  funext r
  rw [M.read,hg,Units.val_one,sub_self,zero_mul,add_zero]

end Compact
end OddZeta.V3.Beta

#lint+ docBlameThm
