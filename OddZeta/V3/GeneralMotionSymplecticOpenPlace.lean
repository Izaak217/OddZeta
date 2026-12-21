module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlaceLie
public import OddZeta.V3.GeneralMotionSymplecticScalar

/-! # A marked place from finite-index dyadic image and Lie data · v3.0.0

The actual compact scalar used by the Kummer calculation follows
from the integral index. The old identity fibre follows separately
from the indicated joint Lie projection.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

open scoped Classical
open GeneralMotion (Arithmetic Marking)

namespace MarkedBasis

variable {I C Γ A B L J Z : Type} [Fintype I] [DecidableEq I] {J₀ : Type} [Fintype J₀] [LinearOrder J₀] [Group Γ]
    [Ring A] [Algebra K A] [FiniteDimensional K A] [AddCommGroup L] [Module K L]
    [FiniteDimensional ℚ V₀] [FiniteDimensional K V] [IsAlgClosed K] [Algebra ℚ_[2] K]
    [Fintype Z] [LinearOrder J] [Fintype J]
    (M : MarkedBasis P₀ P I) {N : ℕ} (E : Frame (M.rational N) (Sp P₀) C)
    {H : Subgroup Γ} {σ : H →* A} {ρ : H →* End K V} {τ : H →* Kˣ}
    {D : Compact.Joint P L} {U : Submodule K L} {g : ℕ}
    {r : Γ → B → K} {u : Γ → C → K} {v : Γ → Affine I J → K}
    {p : H → J → V} {Q : Arithmetic H Z (J × J)}


variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W} {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)}

/-- Construct the marked place without a separate scalar hypothesis.
Finite index is imposed on the compact arithmetic image only. -/
def openPlace (F : Compact.Frame P J₀) (dim : Fintype.card J₀ = 2*g)
    (nd : Perfect P) (cut : D.Cuts g U)
    (ht : ∀ z ∈ U, Compact.Tangent K (σ.prod ρ) (0,D.pr z))
    (sim : ∀ k x y, P.ψ (ρ k x) (ρ k y) = (τ k : K) * P.ψ x y)
    (hr : Read H σ r) (hu : ∀ k : H, u k.val = E.reduced (M.extended N) (ρ k))
    (hH : H.index ≠ 0)
    (stable : ∀ (a : ℤ_[2]) z, z ∈ Λ → (a : ℚ_[2]) • z ∈ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0)
    (ι : W → V) (spans : Submodule.span K (Set.range ι) = ⊤)
    (scale : ∀ (a : ℚ_[2]) x, ι (a • x) = algebraMap ℚ_[2] K a • ι x)
    (action : ∀ k : H, ∀ x, ρ k (ι x) = ι (Φ k.val x))
    (G : Geometry P ρ τ p) (T : Points Q) (hi : LinearIndependent ℚ T.w)
    (mk : Marking Q (repeatAction J ρ) p)
    (e : V ≃ₗ[K] (I → K)) (chart : Charts K I J)
    (hv : ∀ k : H, v k.val = G.column e chart k) :
    Place H E r u v :=
  M.place E F dim nd cut ht sim hr hu (marked_scalar stable index hH ι spans scale action)
    G T hi mk e chart hv

end MarkedBasis
end OddZeta.V3.Symplectic

#lint+ docBlameThm
