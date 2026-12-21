module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionCompact

/-! # Division coordinates of the rotated pole differences · v3.0.0

Use the endpoint at Q for the first path and the origin at infinity
for the opposite-pole divisor. After multiplication by the level the
torsion base point disappears. Arbitrary division roots of the pole
difference then give twice the rotated first displacement on the pure
kernel. No common choice of roots is imposed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Elliptic (rationalPoints)
open TateModule (embed)

variable {Γ K D : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [LinearOrder D]
    {n : ℕ} {P : Polarization K n} {p : Γ → D → Plane K n}

namespace Compact

variable (M : Compact Γ P p)

/-- The Jacobian class of the difference between the rotated point
and its hyperelliptic conjugate, using the origin at infinity. -/
def divisor (Q : rationalPoints M.T.τ) (b : Pole n D) : rationalPoints M.T.τ :=
  let y := (M.R.rational^[index b.val.2.2]) (M.point b.val.2.1 + Q)
  y - (-y)

/-- Multiplication by the level removes the torsion base point. -/
theorem divisor_multiple (Q : rationalPoints M.T.τ) (hQ : n • Q = 0) (b : Pole n D) :
    n • (M.divisor Q b).val =
      n • ((2 : ℕ) • ((M.R.rational^[index b.val.2.2]) (M.point b.val.2.1)).val) := by
  have he (k : ℕ) (x : rationalPoints M.T.τ) :
      n • (M.R.rational^[k]) (x + Q) = n • (M.R.rational^[k]) x := by
    induction k with
    | zero => simp [smul_add,hQ]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← map_nsmul, ← map_nsmul, ih]
  suffices h : n • M.divisor Q b =
      n • ((2 : ℕ) • (M.R.rational^[index b.val.2.2]) (M.point b.val.2.1)) from
    congrArg Subtype.val h
  unfold divisor
  dsimp only
  rw [sub_neg_eq_add,← two_nsmul,smul_comm n 2,he,smul_comm]

end Compact

/-- Dual endpoint coordinates, one for each retained pole pair. -/
abbrev Dual (K : Type) {I : Type} (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  ∀ i, Pole (q i) (J i) → Plane K (q i)

/-- The integral comparison for the dual paths between punctures. -/
structure PoleMarking (M : Compact Γ P p) (d : Γ → Pole n D → Plane K n) where
  /-- The torsion base point relative to the point at infinity. -/
  Q : rationalPoints M.T.τ
  /-- Its order divides the level. -/
  torsion : n • Q = 0
  /-- Integral readings on all the dual paths. -/
  z : Γ → Pole n D → Slot n → ℤ_[2]
  /-- Every reading is marked on the actual doubled divisor. -/
  lifts : M.T.Lifts (M.divisor Q) z
  /-- Arbitrary choices of origins in the dual endpoint extensions. -/
  shift : Pole n D → Plane K n
  /-- Comparison of these relative paths with division coordinates. -/
  read : ∀ g b r, d g b r =
    M.B.e (embed K (z g b)) r + ((M.B.χ r g : K)-1)*shift b r

namespace PoleMarking

variable {M : Compact Γ P p} {d : Γ → Pole n D → Plane K n} (L : PoleMarking M d)

include L in
/-- A dual path between opposite rotated poles moves by twice the
rotation of the corresponding compact displacement. -/
theorem double {g : Γ} (hg : ∀ r, M.B.χ r g = 1) (b : Pole n D) :
    d g b = (2 : ℕ) • rotate P.ζ (index b.val.2.2) (p g b.val.2.1) := by
  have hn := index_bounds b.val.2.2
  have he := M.T.multiple M.full (M.R.lifts M.lifts (index b.val.2.2)) L.lifts
    (M.fixed hg) b.val.2.1 b 2 n (hn.1.trans hn.2).ne' (M.divisor_multiple L.Q L.torsion b)
  have hd : d g b = M.B.e (embed K (L.z g b)) := by
    funext r
    rw [L.read,hg,Units.val_one,sub_self,zero_mul,add_zero]
  rw [hd,he,TateModule.embed_nsmul,map_nsmul,M.kernel hg]
  congr 1
  funext r
  exact M.B.iterate _ _ _

end PoleMarking
end OddZeta.V3.Beta

#lint+ docBlameThm
