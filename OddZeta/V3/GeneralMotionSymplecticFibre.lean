module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticInterpolation
public import OddZeta.V3.GeneralMotionSymplecticJoint
public import OddZeta.V3.LevelMotionTests

/-! # The affine fibre over a joined coefficient row · v3.0.0

Only the old system and the compact system appear in the readout
of coefficients of the affine moments. The sign argument supplies
the full affine freedom over each such readout.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular PolynomialMap)
open Period (Cyclic)

variable {Γ K A B V : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V]
    {H : Subgroup Γ} {σ : H →* A} {ρ : H →* End K V} {r : Γ → B → K}

open scoped Classical
open GeneralMotion (Arithmetic Marking)
open Period (Fibre Powers moments)

/-- A regular row of coefficients together with a dense affine fibre
above each arithmetic point gives the finite moment fibre. -/
theorem read_fibre {S Y : Type} [AddCommGroup S] [Module K S] [Fintype Y] [Fintype B]
    {v : Γ → Y → K} (a : H → S) (w : H → Y → K)
    (hr : ∀ b, ∃ f : S → K, Regular f ∧ ∀ g : H, r g.val b = f (a g))
    (hv : ∀ g : H, v g.val = w g)
    (dense : ∀ f : S × (Y → K) → K, Regular f → (∀ g, f (a g,w g) = 0) →
      ∀ g, ∀ y, f (a g,y) = 0) (N : ℕ) :
    Fibre H r v N := by
  choose f hf he using hr
  intro d hd g hg y
  have hz (h : H) :
      (∑ j, d j * (f j.1 (a h) * moments N (w h) j.2)) = 0 := by
    have hh := hd h.val h.property
    simp only [he,hv] at hh
    exact hh
  have ht := dense _ (LevelMotion.regular_test hf d) hz ⟨g,hg⟩ y
  simpa only [← he] using ht

variable {J I L : Type} [LinearOrder J] [Fintype I] [Fintype J] [Fintype L]
    [Algebra ℚ_[2] K] [CharZero K] [FiniteDimensional K A] [FiniteDimensional K V]
    [Fintype B] {τ : H →* Kˣ} {p : H → J → V} {P : Form K V}
    {D : Arithmetic H L (J × J)} {v : Γ → Affine I J → K}

/-- The fibre property for any regular row on the pure and old matrices. -/
theorem Geometry.fibre (G : Geometry P ρ τ p) (e : V ≃ₗ[K] (I → K))
    (C : Charts K I J) (T : Points D) (hi : LinearIndependent ℚ T.w)
    (M : Marking D (repeatAction J ρ) p)
    (scalar : ∃ s : H, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V))
    (sign : GeneralMotion.SignOver σ ρ)
    (hr : ∀ b, ∃ f : A × End K V → K, Regular f ∧ ∀ g : H, r g.val b = f (σ g,ρ g))
    (hv : ∀ g : H, v g.val = G.column e C g) (N : ℕ) :
    Fibre H r v N :=
  read_fibre (fun g => (σ g,ρ g)) (G.column e C) hr hv
    (fun _ hf hz => G.chart_density e C T hi M scalar sign hf hz) N

variable {Z V₀ C : Type} [Fintype Z] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : Z → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    {W : Words K V degree} {u : Γ → C → K}

omit [CharZero K] [Algebra ℚ_[2] K] [FiniteDimensional K A] [FiniteDimensional K V] [Fintype B] in
/-- Regular readout of the tensor of the old row with the compact row. -/
theorem Frame.read_pair (E : Frame R S₀ C) (hr : Read H σ r)
    (hu : ∀ g : H, u g.val = E.reduced W (ρ g)) (j : B × C) :
    ∃ f : A × End K V → K, Regular f ∧ ∀ g : H, r g.val j.1 * u g.val j.2 = f (σ g,ρ g) := by
  obtain ⟨f,hf,he⟩ := hr j.1
  exact ⟨_,E.regular_pair W hf j.2,fun g => by rw [he,hu]⟩
end OddZeta.V3.Symplectic

#lint+ docBlameThm
