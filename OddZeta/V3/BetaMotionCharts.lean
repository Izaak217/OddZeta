module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionReadings
public import OddZeta.V3.BetaMotionRelative

/-! # Affine charts for the marked relative path rows · v3.0.0

The boundary component is fixed at one. All other coordinates
of each row occur once in the retained array. Consequently a
comparison preserving that boundary induces a bijection of affine
arrays, including the case of no endpoints.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {I K : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- The simultaneous relative rows with one path per endpoint. -/
abbrev Rows (K : Type) (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  ∀ i (j : J i), PathRow K (q i) j

/-- Read the non-boundary coordinates of the path rows. -/
def extract (v : Rows K q J) : Affine q J → K :=
  readAffine (fun i j => (v i j).2.1)
    (fun i b => (v i b.val.1).2.2 ⟨b.val.2,b.property⟩)

/-- A prescribed array, with common boundary value b on every row. -/
def rows (b : K) (y : Affine q J → K) : Rows K q J :=
  fun i j => (b,readFirst y i j,fun k => readCentre y i (pole j k))

/-- The coordinates are read without repetition. -/
theorem extract_rows (b : K) (y : Affine q J → K) : extract (rows b y) = y := by
  funext a
  cases a <;> rfl

/-- All arrays in the fixed-boundary chart arise this way. -/
theorem rows_extract {b : K} {v : Rows K q J} (h : ∀ i j, (v i j).1 = b) :
    rows b (extract v) = v := by
  funext i j
  exact Prod.ext (h i j).symm rfl

variable [Field K]

/-- A family of invertible row comparisons respecting the boundary. -/
structure Charts (K : Type) [Field K] (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] where
  /-- The coordinate change on each complete comparison row. -/
  matrix : ∀ i (j : J i), PathRow K (q i) j ≃ₗ[K] PathRow K (q i) j
  /-- The endpoint component is unchanged. -/
  boundary : ∀ i j v, (matrix i j v).1 = v.1

namespace Charts

variable (C : Charts K q J)

/-- Applying a chart separately to each path. -/
def apply (v : Rows K q J) : Rows K q J := fun i j => C.matrix i j (v i j)

/-- The inverse chart still fixes the boundary. -/
def symm : Charts K q J where
  matrix i j := (C.matrix i j).symm
  boundary i j v := by
    have he := C.boundary i j ((C.matrix i j).symm v)
    rwa [LinearEquiv.apply_symm_apply,eq_comm] at he

/-- Applying a chart and its inverse restores all relative rows. -/
theorem cancel (v : Rows K q J) : C.symm.apply (C.apply v) = v := by
  funext i j
  exact (C.matrix i j).symm_apply_apply _

/-- Coordinate change on an affine array at a given boundary. -/
def move (b : K) (y : Affine q J → K) : Affine q J → K := extract (C.apply (rows b y))

/-- The inverse chart undoes the coordinate change on the same fiber. -/
theorem cancel_move (b : K) (y : Affine q J → K) : C.symm.move b (C.move b y) = y := by
  have h (i : I) (j : J i) : (C.apply (rows b y) i j).1 = b := C.boundary i j _
  rw [move,move,rows_extract h,C.cancel,extract_rows]

/-- The comparison in the boundary-one chart is an affine bijection. -/
def change (b : K) : (Affine q J → K) ≃ (Affine q J → K) where
  toFun := C.move b
  invFun := C.symm.move b
  left_inv := C.cancel_move b
  right_inv := C.symm.cancel_move b

/-- A sum of arrays adds both the boundary value and the affine entries. -/
theorem add (b b' : K) (x y : Affine q J → K) :
    C.move (b + b') (x + y) = C.move b x + C.move b' y := by
  have he : C.apply (rows (b+b') (x+y)) = C.apply (rows b x) + C.apply (rows b' y) := by
    funext i j
    exact map_add (C.matrix i j) (rows b x i j) (rows b' y i j)
  unfold move
  rw [he]
  funext a
  cases a <;> rfl

/-- Scalar multiplication on the full rows in array coordinates. -/
theorem smul (a b : K) (x : Affine q J → K) :
    C.move (a • b) (a • x) = a • C.move b x := by
  have he : C.apply (rows (a • b) (a • x)) = a • C.apply (rows b x) := by
    funext i j
    exact map_smul (C.matrix i j) a (rows b x i j)
  unfold move
  rw [he]
  funext t
  cases t <;> rfl

/-- The boundary-zero restriction gives the invertible linear part. -/
def linear : (Affine q J → K) ≃ₗ[K] (Affine q J → K) where
  toFun := C.move 0
  invFun := C.symm.move 0
  left_inv := C.cancel_move 0
  right_inv := C.symm.cancel_move 0
  map_add' x y := by simpa only [zero_add] using C.add 0 0 x y
  map_smul' a x := by simpa only [RingHom.id_apply,smul_zero] using C.smul a 0 x

/-- The constant column is the chart reading of the original marked path. -/
theorem affine (y : Affine q J → K) : C.move 1 y = C.move 1 0 + C.linear y := by
  change C.move 1 y = C.move 1 0 + C.move 0 y
  simpa only [add_zero,zero_add] using C.add 1 0 0 y

end Charts

namespace Relative

variable {Γ S : Type} [Group Γ] [Algebra ℚ_[2] K] [CommGroup S]
    {π : Γ →* S} {τ : Γ →* Kˣ} {P : ∀ i, Polarization K (q i)}
    {p : Γ → First K q J} {d : Γ → Dual K q J}
    {D : Arithmetic π τ P p} (R : Relative D d)

/-- The relative arithmetic action changes the marked row chart. -/
def charts (g : Γ) : Charts K q J where
  matrix i j := R.row i j g
  boundary i j v := (Prod.mk.inj (R.path_proj g i j v)).1

/-- At the original endpoint column the two sets of coordinates are
exactly the compact displacements and the unscaled puncture entries. -/
theorem readings (g : Γ) :
    (R.charts g).move 1 0 = readAffine (p g) (R.raw g) := by
  funext a
  rcases a with ⟨i,j,r⟩ | ⟨i,b⟩
  · exact congrArg (fun u : PathRow K (q i) j => u.2.1 r) (R.marked g i j)
  · rfl

end Relative
end OddZeta.V3.Beta

#lint+ docBlameThm
