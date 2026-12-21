module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionDensity
public import OddZeta.V3.LevelMotionTests

/-! # Fibre theorem for the all-level relative period row · v3.0.0

All hypotheses are tested on the indicated subgroup itself, with
its own good place and its own dyadic arithmetic data. The coefficient
row is read regularly from the original pure and mixed systems.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Module
open scoped Classical
open GeneralMotion (Arithmetic Marking Good Regular)

variable {Γ K I U M R E B : Type} [Group Γ] [Field K] [Fintype B]
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
    [FiniteDimensional K U] [FiniteDimensional K M]
    [Fintype R] [Fintype E] [Fintype I]
    [CharZero K] [Algebra ℚ_[2] K] [IsAlgClosed K]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
    {H : Subgroup Γ} {P : ∀ i, Polarization K (q i)} {p : H → First K q J}
    {ρ : ∀ i, H →* End K (Plane K (q i))} {τ : H →* Kˣ}
    {σ : H →* End K U} {μ : H →* End K M} {D : Arithmetic H R E}
    {r : Γ → B → K} {v : Γ → Affine q J → K}

/-- The selected affine readings vary freely over every old row in
every finite restriction, at any chosen total degree. -/
theorem fibre (G : Geometry P ρ τ p) (C : Charts K q J) (hq : ∀ i, 3 ≤ q i)
    (L : Marking D (assemble J ρ) p) (hi : LinearIndependent ℤ D.points)
    (W : Good (assemble J ρ) τ σ μ)
    (hr : ∀ b, ∃ f : End K U × End K M → K, Regular f ∧ ∀ g : H, r g.val b = f (σ g,μ g))
    (hv : ∀ g : H, v g.val = G.column C g) (N : ℕ) :
    Period.Fibre H r v N := by
  choose f hf he using hr
  intro d hd g hg y
  have hz (h : H) :
      (∑ j, d j * (f j.1 (σ h,μ h) * Period.moments N (G.column C h) j.2)) = 0 := by
    have hh := hd h.val h.property
    simp only [he,hv] at hh
    exact hh
  have ht := G.joint_density C hq L hi W (regular_test hf d) hz ⟨g,hg⟩ y
  simpa only [← he] using ht
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
