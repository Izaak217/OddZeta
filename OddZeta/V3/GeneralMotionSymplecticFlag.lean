module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSmaller

/-! # The old flag on actual arithmetic matrices · v3.0.0

The old coefficient algebra acts faithfully on a filtered space. Each
graded action either commutes or is read linearly from old compact
blocks. Commuting graded actions need not split over the base field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {g : ℕ} {ι W : Type} [AddCommGroup W] [Module K W]
    {R : ι → Smaller K σ g} {Q : A →ₐ[K] End K W}

/-- Read every older compact block at once. -/
def observe (R : ι → Smaller K σ g) : A →ₗ[K] (∀ i, End K (R i).W) :=
  LinearMap.pi (fun i => (R i).pr)

/-- A graded action on which the actual elements commute. -/
def AbelianStep (σ : G →* A) (Q : A →ₐ[K] End K W) (U U' : Submodule K W) : Prop :=
  ∀ s t : G, ∀ x ∈ U, Q (σ s * σ t - σ t * σ s) x ∈ U'

/-- A graded action obtained by linear readout of the compact actions.
No compatibility is needed on arbitrary matrices in the ambient algebra. -/
def CompactStep (R : ι → Smaller K σ g) (Q : A →ₐ[K] End K W)
    (U U' : Submodule K W) : Prop :=
  ∃ L : (∀ i, End K (R i).W) →ₗ[K] End K W, ∀ s : G, ∀ x ∈ U,
    Q (σ s) x - L (fun i => (R i).action s) x ∈ U'

/-- An old raw system with compact and commuting graded actions. -/
structure Flag (R : ι → Smaller K σ g) (Q : A →ₐ[K] End K W) where
  /-- The original coefficients are visible in this action. -/
  faithful : Function.Injective Q
  /-- Length of the filtration. -/
  depth : ℕ
  /-- Terms of the filtration, extended by zero. -/
  level : ℕ → Submodule K W
  /-- The filtration begins at the whole space. -/
  first : level 0 = ⊤
  /-- The filtration ends at zero. -/
  last : level depth = ⊥
  /-- The filtration is descending. -/
  down : Antitone level
  /-- Every arithmetic element acts on the flag. -/
  stable : ∀ (s : G) j, ∀ x ∈ level j, Q (σ s) x ∈ level j
  /-- All grades are either commuting or read from the compact blocks. -/
  grade : ∀ j, AbelianStep σ Q (level j) (level (j+1)) ∨
    CompactStep R Q (level j) (level (j+1))

/-- A linear constraint on arithmetic matrices holds on their entire span. -/
theorem span_into (L : A →ₗ[K] W) (U : Submodule K W)
    (h : ∀ s, L (σ s) ∈ U) {a : A} (ha : a ∈ imageSpan K σ) : L a ∈ U := by
  have he : imageSpan K σ ≤ U.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact h s
  exact he ha

variable {U U' : Submodule K W} {a b : A}

/-- Commutativity on a grade extends bilinearly from arithmetic images. -/
theorem AbelianStep.span (h : AbelianStep σ Q U U')
    (ha : a ∈ imageSpan K σ) (hb : b ∈ imageSpan K σ)
    {x : W} (hx : x ∈ U) : Q (a*b-b*a) x ∈ U' := by
  let C := LinearMap.mul K A - (LinearMap.mul K A).flip
  let L := Q.toLinearMap.flip x
  refine span_into (L.comp (C.flip b)) U' (fun s => ?_) ha
  exact span_into (L.comp (C (σ s))) U' (fun t => h s t x hx) hb

/-- An element of the arithmetic span with all compact readings zero
acts by zero on a compact grade. -/
theorem CompactStep.span (h : CompactStep R Q U U')
    (ha : a ∈ imageSpan K σ) (hk : ∀ i, (R i).pr a = 0)
    {x : W} (hx : x ∈ U) : Q a x ∈ U' := by
  obtain ⟨L,hL⟩ := h
  have he (s : G) : observe R (σ s) = fun i => (R i).action s :=
    funext fun i => (R i).read s
  have hz : observe R a = 0 := funext hk
  have hm : Q a x - L (observe R a) x ∈ U' := by
    refine span_into ((Q.toLinearMap - L.comp (observe R)).flip x) U' (fun s => ?_) ha
    change Q (σ s) x - L (observe R (σ s)) x ∈ U'
    rw [he]
    exact hL s x hx
  rwa [hz,map_zero,LinearMap.zero_apply,sub_zero] at hm
end OddZeta.V3.Symplectic

#lint+ docBlameThm
