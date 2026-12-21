module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticJoint

/-! # Extension of the marked planes to a larger coefficient field · v3.0.0

The two columns specify the scalar extension of a linear map. We
retain their order, the first path coordinates, and all triangular
coordinates. A splitting field for additional coefficient systems
does not change the arithmetic group.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {Γ K F I : Type} [Group Γ] [Field K] [Field F] {J : I → Type}

namespace Scalars

variable (φ : K →+* F)

/-- Embed both marked coordinates. -/
def vec : V K →+ V F where
  toFun x := (φ x.1,φ x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The marked plane embeds faithfully. -/
theorem vec_injective : Function.Injective (vec φ) := by
  intro x y h
  exact Prod.ext (φ.injective (congrArg Prod.fst h)) (φ.injective (congrArg Prod.snd h))

/-- Compatibility with scalar multiplication. -/
theorem vec_smul (a : K) (v : V K) : vec φ (a • v) = φ a • vec φ v := by
  ext <;> simp [vec]

/-- The two marked columns over the larger field. -/
def mat (A : Mat K) : Mat F := (vec φ A.1, vec φ A.2)

/-- The column formula for endomorphisms without an invertibility hypothesis. -/
theorem end_columns (A : Module.End K (V K)) (x : V K) :
    A x = x.1 • A (1,0) + x.2 • A (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- Extend a linear map by its action on the two marked generators. -/
def linear (A : Module.End K (V K)) : Module.End F (V F) where
  toFun x := x.1 • vec φ (A (1,0)) + x.2 • vec φ (A (0,1))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    ac_rfl
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

/-- Agreement on vectors over the smaller field. -/
theorem linear_apply (A : Module.End K (V K)) (x : V K) :
    linear φ A (vec φ x) = vec φ (A x) := by
  conv_rhs => rw [end_columns A x, map_add, vec_smul, vec_smul]
  rfl

/-- Agreement on the smaller plane gives agreement everywhere. -/
theorem end_ext {A B : Module.End F (V F)} (h : ∀ x, A (vec φ x) = B (vec φ x)) :
    A = B := by
  have h1 : A (1,0) = B (1,0) := by simpa [vec] using h (1,0)
  have h2 : A (0,1) = B (0,1) := by simpa [vec] using h (0,1)
  apply LinearMap.ext
  intro x
  rw [end_columns A x, end_columns B x, h1, h2]

/-- The scalar extension respects composition. -/
theorem linear_mul (A B : Module.End K (V K)) :
    linear φ (A*B) = linear φ A * linear φ B := by
  apply end_ext φ
  intro x
  rw [mul_apply_eq_comp, linear_apply, linear_apply, linear_apply]
  rfl

/-- The identity extends to the identity. -/
theorem linear_one : linear φ 1 = 1 := by
  apply end_ext φ
  intro x
  rw [linear_apply]
  rfl

/-- An automorphism and its inverse, extended simultaneously. -/
def equiv (A : V K ≃ₗ[K] V K) : V F ≃ₗ[F] V F :=
  LinearEquiv.ofLinearMap (linear φ A.toLinearMap) (linear φ A.symm.toLinearMap)
    (by
      have h : A.toLinearMap * A.symm.toLinearMap = (1 : Module.End K (V K)) := by
        apply LinearMap.ext
        intro x
        exact A.apply_symm_apply x
      exact ((linear_mul φ _ _).symm.trans (congrArg (linear φ) h)).trans (linear_one φ))
    (by
      have h : A.symm.toLinearMap * A.toLinearMap = (1 : Module.End K (V K)) := by
        apply LinearMap.ext
        intro x
        exact A.symm_apply_apply x
      exact ((linear_mul φ _ _).symm.trans (congrArg (linear φ) h)).trans (linear_one φ))

/-- The extension of general linear groups is a group homomorphism. -/
def group : (V K ≃ₗ[K] V K) →* (V F ≃ₗ[F] V F) where
  toFun := equiv φ
  map_one' := LinearEquiv.ext (fun x => DFunLike.congr_fun (linear_one φ) x)
  map_mul' A B := LinearEquiv.ext (fun x =>
    DFunLike.congr_fun (linear_mul φ A.toLinearMap B.toLinearMap) x)

/-- Applying an extended matrix to an embedded vector. -/
theorem group_apply (A : V K ≃ₗ[K] V K) (x : V K) :
    group φ A (vec φ x) = vec φ (A x) := linear_apply φ A.toLinearMap x

/-- The matrices with embedded entries, in exactly the same column order. -/
theorem point_group (A : V K ≃ₗ[K] V K) : point (group φ A) = mat φ (point A) := by
  apply Prod.ext
  · simpa [point, mat, vec] using group_apply φ A (1,0)
  · simpa [point, mat, vec] using group_apply φ A (0,1)

/-- Extend all compact representations. -/
def action (ρ : Action Γ K I) : Action Γ F I := fun i => (group φ).comp (ρ i)

/-- Extend all path readings. -/
def paths (x : Block K J) : Block F J := fun i j => vec φ (x i j)

/-- Extend all triangular readings. -/
def centre [∀ i, LinearOrder (J i)] (u : Centre K J) : Centre F J :=
  fun i b => φ (u i b)

end Scalars

end OddZeta.V3.Elliptic

#lint+ docBlameThm
