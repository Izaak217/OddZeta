module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticLevels

/-! # The old flag contributed by each preceding genus · v3.0.0

All copies of the same compact homology appear in one middle
quotient. One projection is enough even when there are many open
rows and the boundary factors have different dimensions.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}
    {P : Form K V}

open Bundle

namespace Geometry

variable (G : Geometry P ρ τ p) [FiniteDimensional K V]
    {h g : ℕ} (dim : finrank K V = 2*h) (lt : h < g)
    (nd : Perfect P) (sim : ∀ s x y, P.ψ (ρ s x) (ρ s y) = (τ s : K) * P.ψ x y)

/-- Project the raw relative representation to its single compact factor. -/
def bundleFactors (_ : Unit) : Smaller K G.bundle g where
  h := h
  lt := lt
  W := V
  basis := finBasisOfFinrankEq _ _ dim
  form := P
  nd := nd
  action := ρ
  sim := fun s => ⟨τ s,sim s⟩
  pr := project K V J
  read := fun _ => rfl

/-- The middle quotient is a repeated copy of the compact action. -/
theorem grade_compact :
    CompactStep (G.bundleFactors dim lt nd sim)
      (AlgHom.id K (End K (Bundle K V J))) (closedPart K V J) (puncturePart K V J) := by
  let L : (∀ i, End K (G.bundleFactors dim lt nd sim i).W) →ₗ[K] End K V :=
    LinearMap.proj ()
  exact ⟨(middle J).comp L,fun s _ hx => G.compact_defect s hx⟩

/-- The three-step old flag follows directly from the relative
representation and the compact pairing comparison. -/
def bundleFlag : Flag (G.bundleFactors dim lt nd sim)
    (AlgHom.id K (End K (Bundle K V J))) where
  faithful := fun _ _ h => h
  depth := 3
  level := levels K V J
  first := rfl
  last := rfl
  down := levels_down
  stable := G.levels_stable
  grade j := by
    match j with
    | 0 => exact .inl G.abelian_boundary
    | 1 => exact .inr (G.grade_compact dim lt nd sim)
    | 2 => exact .inl G.abelian_punctures
    | _+3 =>
      left
      intro s t x hx
      change x = 0 at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
