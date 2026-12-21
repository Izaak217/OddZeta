module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSource

/-! # The new arithmetic source from its marked bases · v3.0.0

The compact containment used by the source follows from the
Gram matrix comparison on the two markings.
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

variable {I C Γ J Z : Type} [Fintype I] [DecidableEq I] [Group Γ]
    [FiniteDimensional ℚ V₀] [FiniteDimensional K V] [Algebra ℚ_[2] K]
    [Fintype Z] [LinearOrder J] [Fintype J]
    (M : MarkedBasis P₀ P I) {N : ℕ} (E : Frame (M.rational N) (Sp P₀) C)
    {H : Subgroup Γ} {ρ : H →* End K V} {τ : H →* Kˣ}
    {g : ℕ}
    {u : Γ → C → K} {v : Γ → Affine I J → K}
    {p : H → J → V} {Q : Arithmetic H Z (J × J)}

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W} {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)}

/-- The individual geometric and integral inputs suffice before
choosing any old row. -/
def source (dim : finrank K V = 2*g) (nd : Perfect P)
    (sim : ∀ k x y, P.ψ (ρ k x) (ρ k y) = (τ k : K) * P.ψ x y)
    (hu : ∀ k : H, u k.val = E.reduced (M.extended N) (ρ k))
    (D : DyadicMark B₀ Λ Φ P ρ) (pol : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0)
    (G : Geometry P ρ τ p) (T : Points Q) (hi : LinearIndependent ℚ T.w)
    (mk : Marking Q (repeatAction J ρ) p)
    (e : V ≃ₗ[K] (I → K)) (chart : Charts K I J)
    (hv : ∀ k : H, v k.val = G.column e chart k) :
    Source g H E u v where
  V := V
  ρ := ρ
  τ := τ
  P := P
  dim := dim
  nd := nd
  sim := sim
  integral := ⟨W,inferInstance,inferInstance,B₀,Λ,Φ,⟨D⟩,pol,index⟩
  W := M.extended N
  inc := M.contains N
  pure := hu
  p := p
  G := G
  L := Z
  Q := Q
  points := T
  independent := hi
  marking := mk
  e := e
  chart := chart
  marked := hv

end MarkedBasis
end OddZeta.V3.Symplectic

#lint+ docBlameThm
