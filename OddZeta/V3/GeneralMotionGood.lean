module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionDensity

/-! # Pure and mixed coefficient systems at a common place · v3.0.0

The pure coefficients have Weil weight one. The mixed action may
have arbitrary extensions and Jordan blocks, with even integral
weights. Both systems are kept in their original endomorphism
algebras throughout the density argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion


open Module
open Frobenius (Scale Homogeneous Path band)

variable {Γ K X Z U M : Type} [Group Γ] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
    {ρ : Γ →* End K X} {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} {σ : Γ →* End K U} {μ : Γ →* End K M}

/-- Weight statements at a single place of good reduction. -/
structure Good (ρ : Γ →* End K X) (τ : Γ →* Kˣ)
    (σ : Γ →* End K U) (μ : Γ →* End K M) where
  /-- The arithmetic Frobenius element in the current group. -/
  γ : Γ
  /-- Squared complex sizes and the cardinality of the residue field. -/
  W : Scale K
  /-- Weil size on the marked compact system. -/
  marked : ∀ a, (ρ γ).HasEigenvalue a → W.size a = W.N
  /-- The Tate multiplier at the chosen place. -/
  multiplier : W.size (τ γ : K) = W.N ^ (2 : ℤ)
  /-- Weil size on every pure coefficient system. -/
  pure : ∀ a, (σ γ).HasEigenvalue a → W.size a = W.N
  /-- Only even weights on the mixed system. -/
  mixed : ∀ a, (μ γ).HasEigenvalue a → ∃ k : ℤ, W.size a = W.N ^ (2*k)

namespace Good

variable (G : Good ρ τ σ μ)

/-- The marked summand has negative sign. -/
theorem compact : Homogeneous G.W (ρ G.γ) (-1) :=
  fun a ha => G.W.pure (G.marked a ha)

/-- The central Tate multiplier has positive sign. -/
theorem tate : (τ G.γ : K) ∈ band G.W 1 :=
  G.W.tate 1 (by simpa only [mul_one] using G.multiplier)

/-- The entire original coefficient action has a joint central sign. -/
theorem old [IsAlgClosed K] [FiniteDimensional K U] [FiniteDimensional K M] :
    Path G.W (fun n => ((σ.prod μ) G.γ)^n) (-1,1) := by
  have hσ : Homogeneous G.W (σ G.γ) (-1) := fun a ha => G.W.pure (G.pure a ha)
  have hμ : Homogeneous G.W (μ G.γ) 1 := by
    intro a ha
    obtain ⟨k,hk⟩ := G.mixed a ha
    exact G.W.tate k hk
  have h := (Frobenius.powers hσ).prod (Frobenius.powers hμ)
  rw [neg_one_smul,one_smul] at h
  exact h

end Good

variable {R I : Type} [Fintype R] [Fintype I] [Algebra ℚ_[2] K]
    [CharZero K] [IsAlgClosed K] [FiniteDimensional K X]
    [FiniteDimensional K U] [FiniteDimensional K M] {P : Arithmetic Γ R I}

/-- Specialization to the original pure and mixed coefficient systems. -/
theorem good_density (D : Dynamics ρ τ x z B) (C : Marking P ρ x)
    (hi : LinearIndependent ℤ P.points) (G : Good ρ τ σ μ)
    (hb : FullBracket B) {f : Point (End K U × End K M) X Z → K} (hf : Regular f)
    (hz : ∀ g, f ((σ g,μ g),x g,z g) = 0) (g : Γ) (v : X) (w : Z) :
    f ((σ g,μ g),v,w) = 0 := by
  have he (h : Γ) : (-1,1) * (σ.prod μ) h * (-1,1) = (σ.prod μ) h := by
    exact Prod.ext (by simp) (by simp)
  exact joint_density D C hi G.compact G.tate G.old he hb hf hz g v w
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
