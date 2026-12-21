module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFibre

/-! # Arithmetic data on each finite restriction · v3.0.0

The old representation is permitted to change with the finite
restriction. The compact point group and its word comparison give
both the sign and the scaled compact tests used in the assembled row.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


open Module
open scoped Classical
open GeneralMotion (Arithmetic Marking)
open Period (Cyclic Fibre Powers moments)

variable {Γ K B C M V₀ J I : Type} [Group Γ] [Field K] [Fintype M]
    [LinearOrder J] [Fintype I] [Fintype J] [AddCommGroup V₀] [Module ℚ V₀]
    [Algebra ℚ_[2] K] [CharZero K]
    {degree : M → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}

/-- Pure comparison, compact Kummer and relative geometry over the subgroup.
The point criterion is on the algebraic points of the Jacobian. -/
structure Place (H : Subgroup Γ) (E : Frame R S₀ C) (r : Γ → B → K)
    (u : Γ → C → K) (v : Γ → Affine I J → K) where
  /-- Algebra for the preceding systems. -/
  A : Type
  /-- Old addition and multiplication. -/
  [ring : Ring A]
  /-- The comparison field acts on the old matrices. -/
  [alg : Algebra K A]
  /-- The old systems have finite rank. -/
  [fdA : FiniteDimensional K A]
  /-- Action on the old systems. -/
  σ : H →* A
  /-- Old coefficients as regular functions of these matrices. -/
  old : Read H σ r
  /-- The new compact module. -/
  V : Type
  /-- Addition in the new compact module. -/
  [addV : AddCommGroup V]
  /-- Scalar structure in the new compact module. -/
  [modV : Module K V]
  /-- The compact module is finite dimensional. -/
  [fdV : FiniteDimensional K V]
  /-- The new compact action. -/
  ρ : H →* End K V
  /-- Tate action. -/
  τ : H →* Kˣ
  /-- The compact group in the arithmetic comparison. -/
  S : Set (End K V)
  /-- Pure group test over the old identity and shift law. -/
  sep : Separation σ ρ S
  /-- Word polynomials in the arithmetic marking. -/
  W : Words K V degree
  /-- Rational compact points are visible after scalar extension. -/
  inc : Contains R S₀ W S
  /-- Reading of the pure quotient row. -/
  pure : ∀ g : H, u g.val = E.reduced W (ρ g)
  /-- A nonidentity scalar for the compact Kummer argument. -/
  scalar : ∃ s : H, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V)
  /-- The pairing on compact homology. -/
  P : Form K V
  /-- Relative lifts of the given endpoints. -/
  p : H → J → V
  /-- Boundary, duality and involution data. -/
  G : Geometry P ρ τ p
  /-- Coordinates of the dyadic product module. -/
  L : Type
  /-- Finite rank of the dyadic product. -/
  [fin : Fintype L]
  /-- Endomorphism and point data on the product. -/
  D : Arithmetic H L (J × J)
  /-- Markings of the projections of matrix-unit translates. -/
  T : Points D
  /-- Independence of the marked points modulo torsion. -/
  points : LinearIndependent ℚ T.w
  /-- Comparison with the dyadic Kummer class and choice of sections. -/
  marking : Marking D (repeatAction J ρ) p
  /-- Basis of compact homology. -/
  e : V ≃ₗ[K] (I → K)
  /-- Charts on complete marked paths. -/
  chart : Charts K I J
  /-- Reading of the relative orbit in these charts. -/
  marked : ∀ g : H, v g.val = G.column e chart g

variable [Fintype B] [Fintype C] {H : Subgroup Γ} {E : Frame R S₀ C}
    {r : Γ → B → K} {u : Γ → C → K} {v : Γ → Affine I J → K}

/-- The joint row is cyclic, with the same bracketing as the tensor
of the coefficient row with the two new comparisons. -/
theorem Place.cyclic (X : Place H E r u v) (hr : Cyclic H r) (N : ℕ) :
    Cyclic H (fun g (j : B × C × Powers (Affine I J) N) =>
      r g j.1 * (u g j.2.1 * moments N (v g) j.2.2)) := by
  let := X.ring
  let := X.alg
  let := X.fdA
  let := X.addV
  let := X.modV
  let := X.fdV
  let := X.fin
  have h₁ := E.joint_cyclic X.sep X.inc hr X.old X.pure
  have h₂ : Fibre H (fun g (j : B × C) => r g j.1 * u g j.2) v N :=
    X.G.fibre X.e X.chart X.T X.points X.marking X.scalar X.sep.sign
      (E.read_pair X.old X.pure) X.marked N
  have h := Period.fibre_cyclic h₁ h₂
  rw [Cyclic,Period.total_iff] at h ⊢
  intro d hd j
  apply h (fun i => d (i.1.1,i.1.2,i.2)) _ ((j.1,j.2.1),j.2.2)
  intro g
  simpa only [Fintype.sum_prod_type,mul_assoc] using hd g
end OddZeta.V3.Symplectic

#lint+ docBlameThm
