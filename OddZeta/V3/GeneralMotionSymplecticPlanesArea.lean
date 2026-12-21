module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesOpen
public import OddZeta.V3.GeneralMotionSymplecticLevels
public import OddZeta.V3.EllipticDuality
import Mathlib.Tactic.Ring

/-! # A plane as a compact factor of genus one · v3.0.0

In any marked basis the alternating form on the plane is the
coordinate area. Every compact action is a similitude for this
form, without any comparison between distinct curves.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Planes

open Module Elliptic
open Period (Cyclic OldRow PairClosed Slice table code geometricRow)
open scoped Classical

variable {Γ K I B : Type} [Group Γ] [Field K] {J : I → Type}
    {ρ : Action Γ K I} {c : Γ → Block K J} {H : Subgroup Γ}

/-- The normalized alternating form of the genus-one plane. -/
def plane (K : Type) [Field K] : Form K (V K) where
  ψ := LinearMap.mk₂ K Period.area
    (by intro a b c; simp [Period.area]; ring)
    (by intro c a b; simp [Period.area]; ring)
    (by intro a b c; simp [Period.area]; ring)
    (by intro c a b; simp [Period.area]; ring)
  skew := by
    intro a b
    change Period.area a b = -Period.area b a
    rw [Period.area,Period.area]
    ring
  nonzero := ⟨(1,0),(0,1),by
    change Period.area ((1,0) : V K) (0,1) ≠ 0
    simp [Period.area]⟩

/-- The two coordinate vectors test perfectness. -/
theorem plane_perfect : Compact.Perfect (plane K) := by
  intro y h
  have h₁ : Period.area ((1,0) : V K) y = 0 := h (1,0)
  have h₂ : Period.area ((0,1) : V K) y = 0 := h (0,1)
  simp [Period.area] at h₁ h₂
  exact Prod.ext h₂ h₁

/-- The actual plane similitude multiplier is the determinant. -/
theorem plane_sim (A : V K ≃ₗ[K] V K) (x y : V K) :
    (plane K).ψ (A x) (A y) = det (point A) * (plane K).ψ x y := by
  change Period.area (A x) (A y) = det (point A) * Period.area x y
  rw [columns A x,columns A y]
  simp only [Period.area,det,point]
  ring

/-- The compact action read as endomorphisms. -/
def compact (ρ : Action Γ K I) (i : I) : Γ →* End K (V K) where
  toFun s := (ρ i s).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' s t := by rw [map_mul]; rfl

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
