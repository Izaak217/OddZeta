module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFlagPlace
public import OddZeta.V3.GeneralMotionSymplecticNext

/-! # Separate arithmetic input for one new compact factor · v3.0.0

Only the single new factor and its relative cohomology occur
here. In particular the source has no parameter for an old action
or its polynomials.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp Perfect)
open GeneralMotion (Arithmetic Marking)
open scoped Classical

variable {Γ K A B : Type} [Group Γ] [Field K] {g h : ℕ}
    {T : RowTheory Γ K} {H H' : Subgroup Γ} {r : Γ → B → K}

variable {D V₀ I J C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    [Fintype J] [LinearOrder J] [Algebra ℚ_[2] K] [CharZero K]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    {E : Frame R S₀ C} {u : Γ → C → K} {v : Γ → Affine I J → K}

/-- The new compact action, arithmetic marking and relative geometry
on one subgroup. There is no joint group-image condition. -/
structure Source (g : ℕ) (H : Subgroup Γ) (E : Frame R S₀ C) (u : Γ → C → K)
    (v : Γ → Affine I J → K) where
  /-- Compact realization over local coefficients. -/
  V : Type
  /-- Addition. -/
  [addV : AddCommGroup V]
  /-- Scalar structure. -/
  [modV : Module K V]
  /-- Finite dimension. -/
  [fdV : FiniteDimensional K V]
  /-- The compact action. -/
  ρ : H →* End K V
  /-- The Tate character. -/
  τ : H →* Kˣ
  /-- The polarization. -/
  P : Form K V
  /-- The genus of this factor. -/
  dim : finrank K V = 2*g
  /-- Perfectness of the polarization. -/
  nd : Perfect P
  /-- Polarization equivariance with the Tate multiplier. -/
  sim : ∀ s x y, P.ψ (ρ s x) (ρ s y) = (τ s : K) * P.ψ x y
  /-- Integral comparison and finite index on this single projection. -/
  integral : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℚ_[2] Y) (B₀ : Form ℚ_[2] Y)
    (Λ : Set Y) (Φ : Γ →* (Y ≃ₗ[ℚ_[2]] Y)), Nonempty (DyadicMark B₀ Λ Φ P ρ) ∧
      Polarized B₀ Λ ∧ Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0
  /-- Compact words after coefficient extension. -/
  W : Words K V degree
  /-- Inclusion of the rational compact points in the marking. -/
  inc : Contains R S₀ W (Sp P)
  /-- The pure row in the marked quotient basis. -/
  pure : ∀ s : H, u s.val = E.reduced W (ρ s)
  /-- Relative lifts of the given endpoints. -/
  p : H → J → V
  /-- Relative geometry with the same Tate character. -/
  G : Geometry P ρ τ p
  /-- Coordinate labels for the dyadic product. -/
  L : Type
  /-- Finite dimensionality of the product. -/
  [fin : Fintype L]
  /-- Endomorphism and point data on the product. -/
  Q : Arithmetic H L (J × J)
  /-- Rational point coordinates, modulo torsion. -/
  points : Points Q
  /-- Independence of these point coordinates. -/
  independent : LinearIndependent ℚ points.w
  /-- Comparison with Kummer lifts. -/
  marking : Marking Q (repeatAction J ρ) p
  /-- Basis of compact homology. -/
  e : V ≃ₗ[K] (I → K)
  /-- Marked path charts. -/
  chart : Charts K I J
  /-- The displayed relative row is the actual path orbit. -/
  marked : ∀ s : H, v s.val = G.column e chart s

attribute [local instance] Source.addV Source.modV Source.fdV Source.fin

namespace Source

variable [IsAlgClosed K] (X : Source g H E u v)

include X in
/-- Every old profile supplies a full marked place for this new
factor. The compact motion at the identity of the old action is
deduced from the genus and the one integral index. -/
theorem place (hH : H.index ≠ 0) (old : Profile g H r) :
    ∃ P : Place H E r u v, P.Size g := by
  obtain ⟨Y,add,modY,B₀,Λ,Φ,⟨D⟩,pol,index⟩ := X.integral
  let _ := add
  let _ := modY
  exact ⟨{
    A := old.A
    σ := old.raw
    old := old.read
    V := X.V
    ρ := X.ρ
    τ := X.τ
    S := Sp X.P
    sep := D.separation pol index hH X.dim X.nd old.flag (fun k => ⟨X.τ k,X.sim k⟩)
    W := X.W
    inc := X.inc
    pure := X.pure
    scalar := D.scalar pol index hH
    P := X.P
    p := X.p
    G := X.G
    L := X.L
    D := X.Q
    T := X.points
    points := X.independent
    marking := X.marking
    e := X.e
    chart := X.chart
    marked := X.marked
  },⟨X.dim,X.nd,X.sim⟩⟩

end Source
end OddZeta.V3.Symplectic

#lint+ docBlameThm
