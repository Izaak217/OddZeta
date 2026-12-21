module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFlagSeparation
public import OddZeta.V3.GeneralMotionSymplecticOpenPlace

/-! # From the marked arithmetic flag to the cyclicity test · v3.0.0

The arithmetic and coefficient comparisons can vary on finite
restrictions. No compact/old separation, tangent lift or Kummer
translation is assumed in this constructor.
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

variable {I C Γ A B J Z : Type} [Fintype I] [DecidableEq I] [Group Γ]
    [Ring A] [Algebra K A] [FiniteDimensional K A]
    [FiniteDimensional ℚ V₀] [FiniteDimensional K V] [IsAlgClosed K] [Algebra ℚ_[2] K]
    [Fintype Z] [LinearOrder J] [Fintype J]
    (M : MarkedBasis P₀ P I) {N : ℕ} (E : Frame (M.rational N) (Sp P₀) C)
    {H : Subgroup Γ} {σ : H →* A} {ρ : H →* End K V} {τ : H →* Kˣ}
    {g : ℕ}
    {r : Γ → B → K} {u : Γ → C → K} {v : Γ → Affine I J → K}
    {p : H → J → V} {Q : Arithmetic H Z (J × J)}

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W} {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)}
    {U ι : Type} [AddCommGroup U] [Module K U] [Fintype ι]
    {R : ι → Smaller K σ g} {Q₀ : A →ₐ[K] End K U}

/-- Arithmetic place under the finite-index hypothesis on the new
projection alone. Its old flag and all its readouts concern the
unmodified arithmetic representations. -/
def flagPlace (dim : finrank K V = 2*g) (nd : Perfect P) (F : Flag R Q₀)
    (sim : ∀ k x y, P.ψ (ρ k x) (ρ k y) = (τ k : K) * P.ψ x y)
    (hr : Read H σ r) (hu : ∀ k : H, u k.val = E.reduced (M.extended N) (ρ k))
    (hH : H.index ≠ 0) (D : DyadicMark B₀ Λ Φ P ρ) (pol : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0)
    (G : Geometry P ρ τ p) (T : Points Q) (hi : LinearIndependent ℚ T.w)
    (mk : Marking Q (repeatAction J ρ) p)
    (e : V ≃ₗ[K] (I → K)) (chart : Charts K I J)
    (hv : ∀ k : H, v k.val = G.column e chart k) :
    Place H E r u v where
  A := A
  σ := σ
  old := hr
  V := V
  ρ := ρ
  τ := τ
  S := Sp P
  sep := D.separation pol index hH dim nd F (fun k => ⟨τ k,sim k⟩)
  W := M.extended N
  inc := M.contains N
  pure := hu
  scalar := D.scalar pol index hH
  P := P
  p := p
  G := G
  L := Z
  D := Q
  T := T
  points := hi
  marking := mk
  e := e
  chart := chart
  marked := hv

end MarkedBasis
end OddZeta.V3.Symplectic

#lint+ docBlameThm
