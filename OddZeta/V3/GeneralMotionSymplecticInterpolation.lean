module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusParity
public import OddZeta.V3.GeneralMotionSymplecticCharts
public import OddZeta.V3.GeneralMotionSymplecticDensity

/-! # Affine interpolation in the marked comparison rows · v3.0.0

After the compact basis is chosen, the relative interpolation remains
valid in any invertible boundary-preserving chart on the complete
family of selected rows.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

open GeneralMotion (Arithmetic Marking Regular SignOver)

namespace Geometry

variable {A L I : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
    [FiniteDimensional K V] [Fintype J] [Fintype L] [Algebra ℚ_[2] K] [CharZero K]
    {σ : Γ →* A} {D : Arithmetic Γ L (J × J)} {P : Form K V} (G : Geometry P ρ τ p)

/-- The arithmetic column in the specified compact basis and path charts. -/
def column (e : V ≃ₗ[K] (I → K)) (C : Charts K I J) (g : Γ) : Affine I J → K :=
  C.move 1 (flatten e (p g,G.raw g))

/-- Marked comparison rows vary over the entire affine space over each
point of the original joint old and compact action. -/
theorem chart_density (e : V ≃ₗ[K] (I → K)) (C : Charts K I J)
    (T : Points D) (hi : LinearIndependent ℚ T.w)
    (M : Marking D (repeatAction J ρ) p)
    (scalar : ∃ s : Γ, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V))
    (S : SignOver σ ρ)
    {f : (A × End K V) × (Affine I J → K) → K} (hf : Regular f)
    (hz : ∀ g, f ((σ g,ρ g),G.column e C g) = 0) (g : Γ) (y : Affine I J → K) :
    f ((σ g,ρ g),y) = 0 := by
  let b : (A × End K V) × (Affine I J → K) := (0,C.move 1 0)
  let L := LinearMap.prodMap (LinearMap.id (R := K) (M := A × End K V))
    (C.linear.toLinearMap.comp (flatten e (J := J)).toLinearMap)
  have he (a : A × End K V) (x : (J → V) × (Pole J → K)) :
      b + L (a,x) = (a,C.move 1 (flatten e x)) :=
    Prod.ext (zero_add _) (C.affine _).symm
  have h (t : Γ) : f (b + L ((σ t,ρ t),p t,G.raw t)) = 0 := by
    rw [he]
    exact hz t
  obtain ⟨u,hu⟩ := (C.change 1).surjective y
  obtain ⟨⟨v,w⟩,hv⟩ := (flatten e (J := J)).surjective u
  have hh := G.joint_density T hi M scalar S (hf.affine b L) h g v w
  rw [he,hv] at hh
  exact hu ▸ hh

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
