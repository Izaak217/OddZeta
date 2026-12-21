module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticGeometry

/-! # Boundary charts for complete symplectic relative rows · v3.0.0

The compact labels refer to a chosen basis of the new homology.
There is one unit boundary at each endpoint, one copy of the compact
coordinates for that endpoint, and exactly one entry for every pole
of the retained upper triangle.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


variable {I J K : Type} [LinearOrder J]

/-- The non-boundary labels of the marked endpoint rows. -/
abbrev Affine (I J : Type) [LinearOrder J] := (J × I) ⊕ Pole J

/-- The actual order of the two types of readings. -/
def readAffine (v : J → I → K) (w : Pole J → K) : Affine I J → K :=
  Sum.elim (fun t => v t.1 t.2) w

/-- The simultaneous row array before fixing the common boundary. -/
abbrev Rows (K I J : Type) [LinearOrder J] := ∀ j : J, PathRow K (I → K) j

/-- Recover the retained affine variables from the full row array. -/
def extract (v : Rows K I J) : Affine I J → K :=
  readAffine (fun j => (v j).2.1) (fun b => (v b.val.1).2.2 ⟨b.val.2,b.property⟩)

/-- Restore the marked rows at the indicated common boundary. -/
def rows (b : K) (y : Affine I J → K) : Rows K I J :=
  fun j => (b,(fun i => y (.inl (j,i))),fun k => y (.inr ⟨(j,k.val),k.property⟩))

/-- For a fixed boundary every retained array is read without repetition. -/
theorem extract_rows (b : K) (y : Affine I J → K) : extract (rows b y) = y := by
  funext a
  cases a <;> rfl

/-- The array and boundary together recover the entire tuple. -/
theorem rows_extract {b : K} {v : Rows K I J} (h : ∀ j, (v j).1 = b) :
    rows b (extract v) = v := by
  funext j
  exact Prod.ext (h j).symm rfl

variable [Field K]

/-- A family of invertible row comparisons respecting the boundary. -/
structure Charts (K : Type) [Field K] (I J : Type) [LinearOrder J] where
  /-- The coordinate change on each complete comparison row. -/
  matrix : ∀ j : J, PathRow K (I → K) j ≃ₗ[K] PathRow K (I → K) j
  /-- The endpoint component is unchanged. -/
  boundary : ∀ j v, (matrix j v).1 = v.1

namespace Charts

variable (C : Charts K I J)

/-- Applying a chart separately to each path. -/
def apply (v : Rows K I J) : Rows K I J := fun j => C.matrix j (v j)

/-- The inverse chart still fixes the boundary. -/
def symm : Charts K I J where
  matrix j := (C.matrix j).symm
  boundary j v := by
    have he := C.boundary j ((C.matrix j).symm v)
    rwa [LinearEquiv.apply_symm_apply,eq_comm] at he

/-- Applying a chart and its inverse restores all relative rows. -/
theorem cancel (v : Rows K I J) : C.symm.apply (C.apply v) = v := by
  funext j
  exact (C.matrix j).symm_apply_apply _

/-- Coordinate change on an affine array at a given boundary. -/
def move (b : K) (y : Affine I J → K) : Affine I J → K := extract (C.apply (rows b y))

/-- The inverse chart undoes the coordinate change on the same fiber. -/
theorem cancel_move (b : K) (y : Affine I J → K) : C.symm.move b (C.move b y) = y := by
  have h (j : J) : (C.apply (rows b y) j).1 = b := C.boundary j _
  rw [move,move,rows_extract h,C.cancel,extract_rows]

/-- The comparison in the boundary-one chart is an affine bijection. -/
def change (b : K) : (Affine I J → K) ≃ (Affine I J → K) where
  toFun := C.move b
  invFun := C.symm.move b
  left_inv := C.cancel_move b
  right_inv := C.symm.cancel_move b

/-- A sum of arrays adds both the boundary value and the affine entries. -/
theorem add (b b' : K) (x y : Affine I J → K) :
    C.move (b + b') (x + y) = C.move b x + C.move b' y := by
  have he : C.apply (rows (b+b') (x+y)) = C.apply (rows b x) + C.apply (rows b' y) := by
    funext j
    exact map_add (C.matrix j) (rows b x j) (rows b' y j)
  unfold move
  rw [he]
  funext a
  cases a <;> rfl

/-- Scalar multiplication on the full rows in array coordinates. -/
theorem smul (a b : K) (x : Affine I J → K) :
    C.move (a • b) (a • x) = a • C.move b x := by
  have he : C.apply (rows (a • b) (a • x)) = a • C.apply (rows b x) := by
    funext j
    exact map_smul (C.matrix j) a (rows b x j)
  unfold move
  rw [he]
  funext t
  cases t <;> rfl

/-- The boundary-zero restriction gives the invertible linear part. -/
def linear : (Affine I J → K) ≃ₗ[K] (Affine I J → K) where
  toFun := C.move 0
  invFun := C.symm.move 0
  left_inv := C.cancel_move 0
  right_inv := C.symm.cancel_move 0
  map_add' x y := by simpa only [zero_add] using C.add 0 0 x y
  map_smul' a x := by simpa only [RingHom.id_apply,smul_zero] using C.smul a 0 x

/-- The constant column is the chart reading of the original marked path. -/
theorem affine (y : Affine I J → K) : C.move 1 y = C.move 1 0 + C.linear y := by
  change C.move 1 y = C.move 1 0 + C.move 0 y
  simpa only [add_zero,zero_add] using C.add 1 0 0 y

end Charts

variable {V : Type} [AddCommGroup V] [Module K V]

/-- A basis of compact homology and the original retained pole slots
give a linear isomorphism to the affine array. -/
def flatten (e : V ≃ₗ[K] (I → K)) :
    ((J → V) × (Pole J → K)) ≃ₗ[K] (Affine I J → K) where
  toFun y := readAffine (fun j => e (y.1 j)) y.2
  invFun y := (fun j => e.symm (fun i => y (.inl (j,i))),fun a => y (.inr a))
  left_inv y := by
    refine Prod.ext ?_ rfl
    funext j
    exact e.symm_apply_apply (y.1 j)
  right_inv y := by
    funext a
    rcases a with ⟨j,i⟩|a
    · exact congrFun (e.apply_symm_apply (fun i => y (.inl (j,i)))) i
    · rfl
  map_add' y z := by
    funext a
    rcases a with ⟨j,i⟩|a
    · exact congrFun (map_add e (y.1 j) (z.1 j)) i
    · rfl
  map_smul' c y := by
    funext a
    rcases a with ⟨j,i⟩|a
    · exact congrFun (map_smul e c (y.1 j)) i
    · rfl
end OddZeta.V3.Symplectic

#lint+ docBlameThm
