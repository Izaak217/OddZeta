module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRotations
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp

/-! # Primitive norm on a chosen rotation line · v3.0.0

An equivariant row of a covering norm is supported on just one
rotation eigenline. A nonzero push-pull multiplier then gives a
nonzero scalar there. Its equivariance also identifies the two
Galois characters, with no global independence of the torus needed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset

variable {Γ K : Type} [Group Γ] [Field K] {n d : ℕ}

/-- The standard split diagonal action. -/
def diagonal (χ : Slot n → Γ →* Kˣ) (g : Γ) (v : Plane K n) : Plane K n :=
  fun r => χ r g * v r

/-- A norm and pullback in split coordinates. Only the selected
target row is required to intertwine rotations and Galois actions. -/
structure NormRow (P : Polarization K n) (χ : Slot n → Γ →* Kˣ)
    (r : Slot n) (i : Fin d) (η : Γ →* Kˣ) where
  /-- The marked pushforward on compact homology. -/
  push : Plane K n →ₗ[K] (Fin d → K)
  /-- The corresponding pullback. -/
  pull : (Fin d → K) →ₗ[K] Plane K n
  /-- The covering multiplier, including denominators cleared in the projector. -/
  degree : K
  /-- This multiplier is nonzero in the coefficient field. -/
  nz : degree ≠ 0
  /-- The push-pull identity on the primitive summand. -/
  push_pull : ∀ v, push (pull v) = degree • v
  /-- Compatibility with the geometric rotation for this label. -/
  rot : ∀ v, push (rotate P.ζ 1 v) i = P.ζ ^ index r * push v i
  /-- Compatibility with arithmetic action. -/
  equiv : ∀ g v, push (diagonal χ g v) i = η g * push v i

namespace NormRow

variable {P : Polarization K n} {χ : Slot n → Γ →* Kˣ}
    {r : Slot n} {i : Fin d} {η : Γ →* Kˣ} (N : NormRow P χ r i η)

/-- The selected row as a linear functional. -/
def row : Plane K n →ₗ[K] K := (LinearMap.proj i).comp N.push

/-- The image of the selected basis vector. -/
def scale : K := N.row (Pi.single r 1)

/-- A coordinate vector of the wrong rotation eigenvalue maps to zero. -/
theorem vanish (s : Slot n) (hs : s ≠ r) (c : K) : N.row (Pi.single s c) = 0 := by
  have hv : rotate P.ζ 1 (Pi.single s c) =
      P.ζ ^ index s • (Pi.single s c : Plane K n) := by
    funext a
    by_cases h : a = s
    · subst a; simp [rotate]
    · simp [rotate, Pi.single_eq_of_ne h]
  have he : N.row (rotate P.ζ 1 (Pi.single s c)) =
      P.ζ ^ index r * N.row (Pi.single s c) := N.rot _
  rw [hv,map_smul,smul_eq_mul] at he
  by_contra hn
  exact hs (eigen_injective P.primitive (mul_right_cancel₀ hn he))

/-- Projection is scalar multiplication on exactly the chosen coordinate. -/
theorem formula (v : Plane K n) : N.push v i = N.scale * v r := by
  change N.row v = _
  conv_lhs => rw [← univ_sum_single v, map_sum]
  rw [sum_eq_single r (fun s _ hs => N.vanish s hs _) (fun h => (h (mem_univ _)).elim)]
  have he : (Pi.single r (v r) : Plane K n) = v r • (Pi.single r 1 : Plane K n) := by
    funext s
    by_cases hs : s = r
    · subst s; simp
    · simp [Pi.single_eq_of_ne hs]
  rw [he,map_smul,smul_eq_mul,mul_comm]
  rfl

/-- Nonvanishing follows from push-pull. -/
theorem scale_ne : N.scale ≠ 0 := by
  have hf := N.formula (N.pull 1)
  rw [N.push_pull,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] at hf
  intro hz
  rw [hz,zero_mul] at hf
  exact N.nz hf

include N in
/-- Equality of the characters of a source and its projected target. -/
theorem same : η = χ r := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply mul_right_cancel₀ N.scale_ne
  have he := N.equiv g 1
  rw [N.formula,N.formula] at he
  simp only [diagonal,Pi.one_apply,mul_one] at he
  exact he.symm.trans (mul_comm _ _)

end NormRow
end OddZeta.V3.Beta

#lint+ docBlameThm
