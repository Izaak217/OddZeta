module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionFibre



/-! # Endomorphism criterion on restricted affine rows · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Module Finset
open scoped Classical
open GeneralMotion (Arithmetic Marking Good Regular)
variable {Γ K I B : Type} [Group Γ] [Field K]
    [Fintype I] [CharZero K] [Algebra ℚ_[2] K] [IsAlgClosed K]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]

/-- Geometry and arithmetic over a finite extension of the field of
definition. The evaluation hypothesis is on endomorphisms of algebraic
points. It does not involve the periods being tested. -/
structure Place (H : Subgroup Γ) (r : Γ → B → K) (v : Γ → Affine q J → K) where
  /-- Index set for the integral Tate module. -/
  R : Type
  /-- Finite rank. -/
  [finR : Fintype R]
  /-- Index set for an integral family of geometric endomorphisms. -/
  E : Type
  /-- Finite family. -/
  [finE : Fintype E]
  /-- Compact product with one marked point on every factor. -/
  D : Arithmetic H R E
  /-- Integral independence of the endomorphism translates. This
  follows from rational evaluation injectivity by Arithmetic.of_evaluation. -/
  points : LinearIndependent ℤ D.points
  /-- Forms on the compact factors. -/
  P : ∀ i, Polarization K (q i)
  /-- Inverse systems of path classes at the marked points. -/
  p : H → First K q J
  /-- Actions on the compact factors. -/
  ρ : ∀ i, H →* End K (Plane K (q i))
  /-- Similitude character. -/
  τ : H →* Kˣ
  /-- Rotations, twists and dual puncture markings. -/
  G : Geometry P ρ τ p
  /-- Passage from integral division readings to compact displacements. -/
  L : Marking D (assemble J ρ) p
  /-- A basis adapted to all the marked relative comparisons. -/
  C : Charts K q J
  /-- Old pure space. -/
  U : Type
  /-- Additive structure. -/
  [addU : AddCommGroup U]
  /-- Scalar multiplication. -/
  [modU : Module K U]
  /-- Original pure action. -/
  σ : H →* End K U
  /-- Old mixed space. -/
  M : Type
  /-- Additive structure. -/
  [addM : AddCommGroup M]
  /-- Scalar multiplication. -/
  [modM : Module K M]
  /-- Original mixed action. -/
  μ : H →* End K M
  /-- The pure action has finite rank. -/
  [fdU : FiniteDimensional K U]
  /-- The mixed action has finite rank. -/
  [fdM : FiniteDimensional K M]
  /-- The Weil sizes at one common good place. -/
  W : Good (assemble J ρ) τ σ μ
  /-- The coefficients are read on the original two systems. -/
  old : ∀ b, ∃ f : End K U × End K M → K, Regular f ∧ ∀ g : H, r g.val b = f (σ g,μ g)
  /-- The same path readings are used in the joined comparison. -/
  marked : ∀ g : H, v g.val = G.column C g

/-- Equality on the full affine fibre of a restricted orbit. -/
theorem Place.lift [Fintype B] {H : Subgroup Γ} {r : Γ → B → K} {v : Γ → Affine q J → K}
    (A : Place H r v) (hq : ∀ i, 3 ≤ q i) (N : ℕ) : Period.Fibre H r v N := by
  let := A.finR
  let := A.finE
  let := A.addU
  let := A.modU
  let := A.addM
  let := A.modM
  let := A.fdU
  let := A.fdM
  exact fibre A.G A.C hq A.L A.points A.W A.old A.marked N

end OddZeta.V3.LevelMotion

#lint+ docBlameThm
