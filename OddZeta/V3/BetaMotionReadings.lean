module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionGrouping

/-! # Indexing the retained beta integrals · v3.0.0

The compact entries appear once for each endpoint. The other
entries consist of the selected ordered pairs and rotations,
with only the first half of the rotations on the diagonal.
No normalization of the pole entries occurs in this indexing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {I K : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- All retained entries, first the compact paths and then the punctures. -/
abbrev Affine (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  Address q J ⊕ (Σ i, Pole (q i) (J i))

/-- Read the two sets of coordinates as one array. -/
def readAffine (x : First K q J) (z : Centre K q J) : Affine q J → K :=
  Sum.elim (fun u => x u.1 u.2.1 u.2.2) (fun u => z u.1 u.2)

/-- The first entries of an indexed array. -/
def readFirst (y : Affine q J → K) : First K q J :=
  fun i j r => y (.inl ⟨i,j,r⟩)

/-- The pole entries of an indexed array. -/
def readCentre (y : Affine q J → K) : Centre K q J :=
  fun i b => y (.inr ⟨i,b⟩)

/-- Reassembling both parts preserves every coordinate. -/
theorem read_parts (y : Affine q J → K) : readAffine (readFirst y) (readCentre y) = y := by
  funext a
  cases a <;> rfl

/-- Every list of path and pole entries occurs. -/
theorem read_surjective (y : Affine q J → K) :
    ∃ x : First K q J, ∃ z : Centre K q J, readAffine x z = y :=
  ⟨_,_,read_parts y⟩

variable [Field K]

/-- The change of indexing is a linear equivalence. -/
def readEquiv (K : Type) [Field K] (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :
    (First K q J × Centre K q J) ≃ₗ[K] (Affine q J → K) where
  toFun u := readAffine u.1 u.2
  invFun y := (readFirst y,readCentre y)
  left_inv _ := rfl
  right_inv := read_parts
  map_add' _ _ := by funext a; cases a <;> rfl
  map_smul' _ _ := by funext a; cases a <;> rfl

namespace Test

variable {A : Type} [Ring A] [Algebra K A]

/-- A single retained coordinate is polynomial on simultaneous curves. -/
theorem affine (j : Affine q J) :
    Test (fun (_ : A) (x : First K q J) z => readAffine x z j) := by
  rcases j with ⟨i,j,r⟩ | ⟨i,b⟩
  · exact first (A := A) (Z := Centre K q J)
      { toFun := fun x : First K q J => x i j r
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · exact centre (A := A) (X := First K q J)
      { toFun := fun z : Centre K q J => z i b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

/-- Every old matrix entry is a joint polynomial test. -/
theorem entry {X Z : Type} [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    {n : ℕ} (i j : Fin n) :
    Test (fun (a : Matrix (Fin n) (Fin n) K) (_ : X) (_ : Z) => a i j) :=
  old { toFun := fun a : Matrix (Fin n) (Fin n) K => a i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

/-- A monomial in any finite set of retained entries. -/
theorem monomial (s : Finset (Affine q J)) (e : Affine q J → ℕ) :
    Test (fun (_ : A) (x : First K q J) z => ∏ j ∈ s, readAffine x z j ^ e j) :=
  prod s (fun j _ x z => readAffine x z j ^ e j) (fun j _ => (affine j).pow _)

end Test
end OddZeta.V3.Beta

#lint+ docBlameThm
