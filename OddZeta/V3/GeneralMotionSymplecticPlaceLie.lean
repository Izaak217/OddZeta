module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticAction
public import OddZeta.V3.GeneralMotionSymplecticPlace

/-! # A marked arithmetic place from joint Lie data · v3.0.0

The new compact system is separated from all earlier systems by
the indicated Lie cuts. The arithmetic Kummer criterion still uses
a genuine scalar in the arithmetic compact projection.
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

/-- Construct one place directly from joint Lie data, compact comparisons
and marked arithmetic paths. The common Tate multiplier is explicit to cover
the empty family of endpoints as well. -/
def place (F : Compact.Frame P J₀) (dim : Fintype.card J₀ = 2*g)
    (nd : Perfect P) (cut : D.Cuts g U)
    (ht : ∀ z ∈ U, Compact.Tangent K (σ.prod ρ) (0,D.pr z))
    (sim : ∀ k x y, P.ψ (ρ k x) (ρ k y) = (τ k : K) * P.ψ x y)
    (hr : Read H σ r) (hu : ∀ k : H, u k.val = E.reduced (M.extended N) (ρ k))
    (scalar : ∃ s : H, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V))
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
  sep := Compact.separation F dim nd cut ht (fun k => ⟨τ k,sim k⟩)
  W := M.extended N
  inc := M.contains N
  pure := hu
  scalar := scalar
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
