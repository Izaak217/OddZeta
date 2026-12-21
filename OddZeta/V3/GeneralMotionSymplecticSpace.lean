module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSign
public import Mathlib.Data.Fintype.Sets
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Coordinates of one symplectic factor with moving poles · v3.0.0

One copy of compact homology is retained per marked point. The
punctures in the row starting at the fixed branch point and ending
at the i-th marked point have labels j at least i.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


/-- One selected upper triangular pole slot. -/
abbrev Pole (J : Type) [LinearOrder J] := {a : J × J // a.1 ≤ a.2}

/-- The poles assigned to one chosen endpoint. -/
abbrev Punct {J : Type} [LinearOrder J] (j : J) := {k : J // j ≤ k}

/-- The relative path including the boundary, compact and puncture coordinates. -/
abbrev PathRow (K V : Type) {J : Type} [LinearOrder J] (j : J) :=
  K × V × (Punct j → K)

/-- The compact relative system joining one puncture to infinity. -/
abbrev PoleRow (K V : Type) := K × V

/-- The alternating form on compact cycles. Only nontriviality is
needed for the generation of all upper triangular entries. -/
structure Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  /-- The bilinear pairing. -/
  ψ : V →ₗ[K] V →ₗ[K] K
  /-- Skew symmetry. -/
  skew : ∀ x y, ψ x y = -ψ y x
  /-- At least one pair has nonzero intersection. -/
  nonzero : ∃ x y, ψ x y ≠ 0

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

/-- The natural action in each marked compact coordinate. -/
def repeatAction (J : Type) (ρ : Γ →* End K V) : Γ →* End K (J → V) where
  toFun g :=
    { toFun y j := ρ g (y j)
      map_add' := by intro u v; funext j; exact map_add _ _ _
      map_smul' := by intro a u; funext j; exact map_smul _ a _ }
  map_one' := by
    apply LinearMap.ext
    intro y
    funext j
    change ρ 1 (y j) = y j
    rw [map_one,one_apply_eq_self]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro y
    funext j
    change ρ (g*h) (y j) = ρ g (ρ h (y j))
    rw [map_mul,mul_apply_eq_comp]

/-- The linear repetition gives the required extension on arbitrary endomorphisms. -/
def copies (J : Type) (ρ : Γ →* End K V) : GeneralMotion.Copies ρ (repeatAction J ρ) where
  op :=
    { toFun := fun M => LinearMap.pi fun j => M.comp (LinearMap.proj j)
      map_add' := by intro M N; ext y j; rfl
      map_smul' := by intro a M; ext y j; rfl }
  unit := by ext y j; rfl
  action g := by ext y j; rfl

/-- Central cross term of the normalized product. -/
def cross (P : Form K V) : (J → V) →ₗ[K] (J → V) →ₗ[K] (Pole J → K) :=
  LinearMap.mk₂ K (fun x y a => P.ψ (x a.val.2) (y a.val.1))
    (by intro x x' y; funext a; simp)
    (by intro c x y; funext a; simp)
    (by intro x y y'; funext a; simp)
    (by intro c x y; funext a; simp)

/-- The commutator entry is the sum of the two interchanged pairings. -/
theorem bracket (P : Form K V) (x y : J → V) (a : Pole J) :
    (cross P x y - cross P y x) a =
      P.ψ (x a.val.2) (y a.val.1) + P.ψ (x a.val.1) (y a.val.2) := by
  change P.ψ (x a.val.2) (y a.val.1) - P.ψ (y a.val.2) (x a.val.1) = _
  rw [P.skew (y a.val.2),sub_neg_eq_add]
end OddZeta.V3.Symplectic

#lint+ docBlameThm
