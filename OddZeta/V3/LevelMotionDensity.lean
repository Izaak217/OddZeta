module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionLaw
public import OddZeta.V3.LevelMotionRestore
public import OddZeta.V3.LevelMotionCharts
public import OddZeta.V3.GeneralMotionGood

/-! # Arithmetic density of the retained integral rows · v3.0.0

First use the geometric and dyadic inputs on the complete action.
Then restore the chosen puncture scales and move to any boundary
preserving comparison chart. Arbitrary polynomial tests on the
original old systems and the resulting affine column are allowed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Module
open Beta (Slot index)

variable {Γ K I : Type} [Group Γ] [Field K]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J}
    {ρ : ∀ i, Γ →* End K (Plane K (q i))} {τ : Γ →* Kˣ}
open GeneralMotion (Arithmetic Marking Good Regular)

variable {U M R E : Type}
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
    [FiniteDimensional K U] [FiniteDimensional K M]
    [Fintype R] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    [CharZero K] [Algebra ℚ_[2] K] [IsAlgClosed K]

namespace Geometry

variable {σ : Γ →* End K U} {μ : Γ →* End K M} {D : Arithmetic Γ R E}
    (G : Geometry P ρ τ p)

/-- The marked path orbit in a subsequent comparison chart. -/
def column (C : Charts K q J) (g : Γ) : Affine q J → K :=
  C.move 1 ((G.charts g).move 1 0)

/-- Independent variation of all selected arithmetic rows over each old point,
with the actual puncture normalizations and comparison charts restored. -/
theorem joint_density (C : Charts K q J) (hq : ∀ i, 3 ≤ q i)
    (L : Marking D (assemble J ρ) p) (hi : LinearIndependent ℤ D.points)
    (W : Good (assemble J ρ) τ σ μ)
    {f : ((End K U × End K M) × (Affine q J → K)) → K} (hf : Regular f)
    (hz : ∀ g, f ((σ g,μ g),G.column C g) = 0) (g : Γ) (y : Affine q J → K) :
    f ((σ g,μ g),y) = 0 := by
  let b : (End K U × End K M) × (Affine q J → K) := (0,C.move 1 0)
  let A := LinearMap.prodMap (LinearMap.id (R := K) (M := End K U × End K M))
    (C.linear.toLinearMap.comp G.restore)
  have he (a : End K U × End K M) (x : First K q J × Centre K q J) :
      b + A (a,x) = (a,C.move 1 (G.restore x)) :=
    Prod.ext (zero_add _) (C.affine _).symm
  have h (h : Γ) : f (b + A ((σ h,μ h),p h,G.normalized h)) = 0 := by
    rw [he,G.restore_normalized,← G.readings]
    exact hz h
  obtain ⟨u,hu⟩ := (C.change 1).surjective y
  obtain ⟨⟨v,w⟩,hv⟩ := G.restore_surjective u
  have hh := GeneralMotion.good_density G.dynamics L hi W (brackets_full P hq)
    (hf.affine b A) h g v w
  rw [he,hv] at hh
  exact hu ▸ hh

end Geometry
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
