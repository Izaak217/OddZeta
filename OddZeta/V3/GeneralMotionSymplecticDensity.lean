module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticLaw
public import OddZeta.V3.GeneralMotionSymplecticSpan
public import OddZeta.V3.GeneralMotionSymplecticPoints
public import OddZeta.V3.GeneralMotionOld

/-! # Joint density of the symplectic relative rows · v3.0.0

Only the old and pure systems enter the sign test. The arithmetic
kernel used in the Kummer calculation is the kernel of the new
compact and Tate actions alone. Neither a lift of a point of an
algebraic group nor equality of two different kernels is assumed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

open GeneralMotion (Arithmetic Marking Regular SignOver KernelSpan)

namespace Geometry

variable {A L : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
    [FiniteDimensional K V] [Fintype J] [Fintype L] [Algebra ℚ_[2] K] [CharZero K]
    {σ : Γ →* A} {D : Arithmetic Γ L (J × J)} {P : Form K V} (G : Geometry P ρ τ p)

include G in
omit [FiniteDimensional K V] [CharZero K] in
/-- The Sah commutators on the actual compact and Tate kernel span
the full compact displacement space. -/
theorem kernel (T : Points D) (hi : LinearIndependent ℚ T.w)
    (M : Marking D (repeatAction J ρ) p)
    (scalar : ∃ s : Γ, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V)) :
    KernelSpan ρ τ p := by
  obtain ⟨_,_,hd,hs⟩ := scalar
  exact G.dynamics.kernel_span M (T.independent hi) (copies J ρ) hd hs

/-- Relative interpolation over all original compact and old matrices.
All finite restrictions use their own scalar and their own arithmetic data. -/
theorem joint_density (T : Points D) (hi : LinearIndependent ℚ T.w)
    (M : Marking D (repeatAction J ρ) p)
    (scalar : ∃ s : Γ, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V))
    (S : SignOver σ ρ)
    {f : ((A × End K V) × (J → V) × (Pole J → K)) → K} (hf : Regular f)
    (hz : ∀ g, f ((σ g,ρ g),p g,G.raw g) = 0) (g : Γ) (v : J → V) (w : Pole J → K) :
    f ((σ g,ρ g),v,w) = 0 := by
  let F := LinearMap.prodMap (LinearMap.id (R := K) (M := A × End K V))
    G.restore.toLinearMap
  have ht := (GeneralMotion.PolynomialMap.linear F).pull hf
  have h (u : Γ) : f (F ((σ u,ρ u),p u,G.normalized u)) = 0 := by
    change f ((σ u,ρ u),G.restore (p u,G.normalized u)) = 0
    rw [G.restore_normalized]
    exact hz u
  obtain ⟨⟨v',w'⟩,he⟩ := G.restore.surjective (v,w)
  have hy := G.dynamics.arbitrary_old (copies J ρ) S (G.kernel T hi M scalar)
    P.full ht h g v' w'
  change f ((σ g,ρ g),G.restore (v',w')) = 0 at hy
  rwa [he] at hy

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
