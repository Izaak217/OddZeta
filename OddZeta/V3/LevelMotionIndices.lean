module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRotations
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-! # Retained rows on all integral levels · v3.0.0

At an even level the middle compact exponent has residues and
is omitted. Off a diagonal the first rotation is omitted. On a
diagonal the retained rotations start at the middle and stop before
the last nonidentity rotation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta (Slot index)

/-- A compact label with the middle exponent omitted in even degree. -/
abbrev Compact (n : ℕ) := {r : Slot n // 2 * index r ≠ n}

/-- The retained ordered triples at either parity of the level. -/
abbrev Valid (n : ℕ) {D : Type} [LinearOrder D] (b : D × D × Slot n) : Prop :=
  (b.1 < b.2.1 ∧ (Odd n ∨ 2 ≤ index b.2.2)) ∨
  (b.1 = b.2.1 ∧ ((Odd n ∧ 2 * index b.2.2 < n) ∨
    (Even n ∧ n ≤ 2 * index b.2.2 ∧ index b.2.2 + 1 < n)))

/-- The prescribed puncture labels for a complete level. -/
abbrev Pole (n : ℕ) (D : Type) [LinearOrder D] := {b : D × D × Slot n // Valid n b}

/-- The punctures retained for the marked path ending at j. -/
abbrev Punct (n : ℕ) {D : Type} [LinearOrder D] (j : D) :=
  {b : D × Slot n // Valid n (j,b)}

/-- All compact coordinates of a level in the split basis. -/
abbrev Plane (K : Type) (n : ℕ) := Compact n → K

variable {I K : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- One compact vector per endpoint. -/
abbrev First (K : Type) (q : I → ℕ) (J : I → Type) :=
  ∀ i, J i → Plane K (q i)

/-- One central entry per retained triple. -/
abbrev Centre (K : Type) (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  ∀ i, Pole (q i) (J i) → K

/-- The combined index of the compact and puncture columns. -/
abbrev Affine (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  (Σ i, J i × Compact (q i)) ⊕ (Σ i, Pole (q i) (J i))

/-- The retained affine coordinates in their marked order. -/
def readAffine (x : First K q J) (z : Centre K q J) : Affine q J → K :=
  Sum.elim (fun u => x u.1 u.2.1 u.2.2) (fun u => z u.1 u.2)

/-- Every retained array has unique compact and puncture coordinates. -/
theorem read_surjective (y : Affine q J → K) :
    ∃ x : First K q J, ∃ z : Centre K q J, readAffine x z = y := by
  refine ⟨fun i j r => y (.inl ⟨i,j,r⟩),fun i b => y (.inr ⟨i,b⟩),?_⟩
  funext a
  cases a <;> rfl
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
