module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesGrades

/-! # All old genus-one actions on the same group · v3.0.0

The raw algebra is the direct product of the individual curve
endomorphism algebras. The image is the actual simultaneous
arithmetic image, and need not fill this product.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Planes

open Module Elliptic
open Period (Cyclic OldRow PairClosed Slice table code geometricRow)
open scoped Classical

variable {Γ K I B : Type} [Group Γ] [Field K] {J : I → Type}
    {ρ : Action Γ K I} {c : Γ → Block K J} {H : Subgroup Γ}

open _root_.OddZeta.V3.Symplectic.Bundle

variable [∀ i, LinearOrder (J i)] {d : Γ → Block K J} (R : Relative ρ c d)

/-- The simultaneous compact and path module with a separate
endpoint index set on each curve. -/
abbrev JointSpace (K : Type) {I : Type} (J : I → Type) [∀ i, LinearOrder (J i)] :=
  ∀ i, Bundle K (V K) (J i)

/-- The ambient matrix algebra with its marked summand projections. -/
abbrev Operators (K : Type) [Field K] {I : Type} (J : I → Type)
    [∀ i, LinearOrder (J i)] := ∀ i, End K (Bundle K (V K) (J i))

/-- The true simultaneous arithmetic action. -/
def aggregate : Γ →* Operators K J where
  toFun s i := part R i s
  map_one' := funext fun i => map_one (part R i)
  map_mul' s t := funext fun i => map_mul (part R i) s t

/-- Blockwise action without changing any basis. -/
def diagonal (K : Type) [Field K] {I : Type} (J : I → Type)
    [∀ i, LinearOrder (J i)] : Operators K J →ₐ[K] End K (JointSpace K J) where
  toFun M :=
    { toFun := fun v i => M i (v i)
      map_add' := fun _ _ => funext fun i => map_add (M i) _ _
      map_smul' := fun _ _ => funext fun i => map_smul (M i) _ _ }
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

/-- Each summand separately tests faithfulness of the action. -/
theorem diagonal_injective : Function.Injective (diagonal K J) := by
  intro M L he
  funext i
  apply LinearMap.ext
  intro x
  let v : JointSpace K J := Pi.single i x
  have hv : v i = x := by simp [v]
  have h := congrFun (DFunLike.congr_fun he v) i
  change M i (v i) = L i (v i) at h
  rwa [hv] at h

/-- The level of the simultaneous flag on all compact and relative
summands. -/
def layer (K : Type) [Field K] {I : Type} (J : I → Type)
    [∀ i, LinearOrder (J i)] (n : ℕ) : Submodule K (JointSpace K J) where
  carrier := {x | ∀ i, x i ∈ levels K (V K) (J i) n}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy i => Submodule.add_mem _ (hx i) (hy i)
  smul_mem' := fun c _ hx i => Submodule.smul_mem _ c (hx i)

/-- The repeated action of the compact planes in the middle grade. -/
def repeated (K : Type) [Field K] {I : Type} (J : I → Type)
    [∀ i, LinearOrder (J i)] : (I → End K (V K)) →ₗ[K] Operators K J where
  toFun M i := middle (J i) (M i)
  map_add' M L := funext fun i => map_add (middle (J i)) (M i) (L i)
  map_smul' c M := funext fun i => map_smul (middle (J i)) c (M i)

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
