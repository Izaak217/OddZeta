module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticChange
public import OddZeta.V3.EllipticOrbits

/-! # The marked arithmetic orbit over a splitting field · v3.0.0

The dyadic index and the Mordell–Weil hypotheses are imposed over the
original marked field. All matrix and polynomial tests may be taken
over an arbitrary field extension. This permits the simultaneous use
of split CM characters among the old coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open Scalars

variable {Γ K F I : Type} [Group Γ] [Field K] [Field F] [CharZero K] [CharZero F]
    [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    {ρ : Action Γ K I} {c d : Γ → Block K J} {z : Γ → Centre K J}
    {S : Type} [Group S] [Group.IsSolvable S]

omit [CharZero K] in
/-- Scalar extension of the simultaneous arithmetic specialization with
the original group and the original absolute and affine coordinates. -/
theorem joint_extension (φ : K →+* F) (hc : Crossed ρ c) (hz : Lifted ρ c z)
    (ho : OpenImage ρ) (hi : KummerIndependent ρ c) (σ : Γ →* S)
    (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : (I → Mat F) → Block F J → Centre F J → F}
    (hm : ∀ x u, Regular (fun M => f M x u))
    (hp : ∀ M u, LineTest F (fun x => f M x u)) (hq : ∀ M x, LineTest F (f M x))
    (h : ∀ g ∈ σ.ker ⊓ H, f (fun i => mat φ (point (ρ i g))) (paths φ (c g))
      (centre φ (z g)) = 0)
    (M : I → Mat F) (hd : ∀ i, det (M i) = 1) (x : Block F J) (u : Centre F J) :
    f M x u = 0 := by
  refine joint_solvable (crossed φ hc) (lifted φ hz) (openImage φ ho)
    (independent φ hc ho hi) σ H hh hm hp hq ?_ M hd x u
  intro g hg
  simpa only [action, MonoidHom.comp_apply, point_group, Function.comp_apply] using h g hg

namespace Relative

variable (φ : K →+* F) (R : Relative ρ c d)

/-- Undo the bracket normalization over the larger field. -/
def restoreOver : Centre F J →ₗ[F] Centre F J where
  toFun u i b := (φ (R.scale i b))⁻¹ * u i b
  map_add' u v := by funext i b; exact mul_add _ _ _
  map_smul' a u := by funext i b; exact mul_left_comm _ a _

omit [Fintype I] [∀ i, Fintype (J i)] [CharZero F] in
/-- The original marked entries are recovered after the coefficient change. -/
theorem restoreOver_normalized (g : Γ) :
    R.restoreOver φ (centre φ (R.normalized g)) = centre φ (R.raw g) := by
  funext i b
  have hn : R.scale i b ≠ 0 := (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne
  change (φ (R.scale i b))⁻¹ * φ (R.scale i b * R.raw g i b) = _
  rw [map_mul, inv_mul_cancel_left₀ (by simpa using φ.injective.ne hn : φ (R.scale i b) ≠ 0)]
  rfl

omit [Fintype I] [∀ i, Fintype (J i)] [CharZero F] in
/-- The inverse rescaling is onto the entire space over the extension. -/
theorem restoreOver_surjective : Function.Surjective (R.restoreOver φ) := by
  intro u
  refine ⟨fun i b => φ (R.scale i b) * u i b,?_⟩
  funext i b
  have hn : R.scale i b ≠ 0 := (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne
  exact inv_mul_cancel_left₀ (by simpa using φ.injective.ne hn : φ (R.scale i b) ≠ 0) _

end Relative

/-- Directly use the original marked coordinates over an arbitrary splitting field.
The dyadic absolute and path representations need no additional image hypotheses. -/
theorem arithmetic_extension {ρ₀ : Action Γ ℚ_[2] I} {c₀ d₀ : Γ → Block ℚ_[2] J}
    (φ : ℚ_[2] →+* F) (ho : Lombardo ρ₀)
    (M : Markings ρ₀ c₀) (N : PoleMarkings M d₀) (R : Relative ρ₀ c₀ d₀)
    (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : (I → Mat F) → Block F J → Centre F J → F}
    (hm : ∀ x u, Regular (fun A => f A x u))
    (hp : ∀ A u, LineTest F (fun x => f A x u)) (hq : ∀ A x, LineTest F (f A x))
    (h : ∀ g ∈ σ.ker ⊓ H, f (fun i => mat φ (point (ρ₀ i g))) (paths φ (c₀ g))
      (centre φ (R.raw g)) = 0)
    (A : I → Mat F) (hA : ∀ i, det (A i) = 1) (x : Block F J) (u : Centre F J) :
    f A x u = 0 := by
  obtain ⟨v,rfl⟩ := R.restoreOver_surjective φ u
  refine joint_extension φ M.crossed (R.lifted N.double) ho.openImage M.independent σ H hh
    (f := fun B y w => f B y (R.restoreOver φ w)) (fun y w => hm y _)
    (fun B w => hp B _) (fun B y => (hq B y).comp (R.restoreOver φ)) ?_ A hA x v
  intro g hg
  rw [R.restoreOver_normalized]
  exact h g hg

end OddZeta.V3.Elliptic

#lint+ docBlameThm
