module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticBundleRead
public import OddZeta.V3.GeneralMotionSymplecticJoint

/-! # Readouts survive enlargement by a relative bundle · v3.0.0

The entire next coefficient row is polynomial in the raw joined
representation, even though that row itself uses quotient projections
and bounded symmetric powers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

open scoped Classical
open Period (Powers moments)

variable {B C I J V Γ : Type} [Group Γ] [LinearOrder J] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module K V] {P : Form K V} {H : Subgroup Γ} {σ : H →* A}
    {ρ : H →* End K V} {τ : H →* Kˣ} {p : H → J → V}
    {r : Γ → B → K} {u : Γ → C → K} {v : Γ → Affine I J → K}
    {D V₀ : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    (E : Frame R S₀ C) {W : Words K V degree}

/-- Column ordering of the successor row, with one block of retained
affine moments per old and compact coordinate. -/
def joined (r : Γ → B → K) (u : Γ → C → K) (v : Γ → Affine I J → K)
    (N : ℕ) (s : Γ) (j : B × C × Powers (Affine I J) N) : K :=
  r s j.1 * (u s j.2.1 * moments N (v s) j.2.2)

/-- The old and new orbit readouts lift to regular functions on the
raw product algebra, using the quotient and the given path charts. -/
theorem joined_read (G : Geometry P ρ τ p) (e : V ≃ₗ[K] (I → K))
    (chart : Charts K I J) (hr : Read H σ r)
    (hu : ∀ s : H, u s.val = E.reduced W (ρ s))
    (hv : ∀ s : H, v s.val = G.column e chart s) (N : ℕ) :
    Read H (σ.prod G.bundle) (joined r u v N) := by
  intro j
  obtain ⟨f,hf,he⟩ := hr j.1
  let Q := Bundle.project K V J
  have hc := (PolynomialMap.linear Q).pull (E.reduced_regular W j.2.1)
  have hm := Bundle.moment e chart j.2.2
  have ha := PolynomialMap.linear (LinearMap.fst K A (End K (Bundle K V J)))
  have hb := PolynomialMap.linear (LinearMap.snd K A (End K (Bundle K V J)))
  refine ⟨_,(ha.pull hf).mul (hb.pull (hc.mul hm)),fun s => ?_⟩
  change joined r u v N s.val j = f (σ s) * (E.reduced W (Q (G.bundle s)) j.2.1 *
    moments N (Bundle.array e chart (G.bundle s)) j.2.2)
  rw [joined,he,hu,hv,Bundle.array_eq]
  rfl
end OddZeta.V3.Symplectic

#lint+ docBlameThm
