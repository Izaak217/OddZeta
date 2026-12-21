module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticProduct

/-! # Compact grade readouts in a direct sum · v3.0.0

The two lists of compact factors are joined by the disjoint sum.
Each original compact grade is read in its own summand.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {B W Y : Type} [Ring B] [Algebra K B]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    {Q : A →ₐ[K] End K W} {T : B →ₐ[K] End K Y} {τ : G →* B}

variable {g g' : ℕ} {ι κ : Type} {R : ι → Smaller K σ g}
    {S : κ → Smaller K τ g'} (le : g ≤ g')

/-- Transport an operator readout through a fixed pair of linear maps. -/
def via {X : Type} [AddCommGroup X] [Module K X] (e : X →ₗ[K] End K W)
    (u : W →ₗ[K] Y) (p : Y →ₗ[K] W) : X →ₗ[K] End K Y where
  toFun x := u.comp ((e x).comp p)
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

/-- Read the left factors on a larger list. -/
def leftRead (R : ι → Smaller K σ g) (S : κ → Smaller K τ g')
    (L : (∀ i, End K (R i).W) →ₗ[K] End K W) :
    (∀ i, End K (productBlocks R S le i).W) →ₗ[K] End K (W × Y) :=
  let e : (∀ i, End K (productBlocks R S le i).W) →ₗ[K] (∀ i, End K (R i).W) :=
    { toFun := fun z i => z (.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  via (L.comp e)
    (LinearMap.inl K W Y) (LinearMap.fst K W Y)

/-- Read the right factors on a larger list. -/
def rightRead (R : ι → Smaller K σ g) (S : κ → Smaller K τ g')
    (L : (∀ k, End K (S k).W) →ₗ[K] End K Y) :
    (∀ i, End K (productBlocks R S le i).W) →ₗ[K] End K (W × Y) :=
  let e : (∀ i, End K (productBlocks R S le i).W) →ₗ[K] (∀ k, End K (S k).W) :=
    { toFun := fun z k => z (.inr k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  via (L.comp e)
    (LinearMap.inr K W Y) (LinearMap.snd K W Y)

/-- A left compact grade while the right summand has yet to change. -/
theorem CompactStep.left {U U' : Submodule K W} (h : CompactStep R Q U U') :
    CompactStep (productBlocks R S le) (productAction Q T) (U.prod ⊤) (U'.prod ⊤) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨leftRead le R S L,fun s x hx => ⟨hL s x.1 hx.1,Submodule.mem_top⟩⟩

/-- A right compact grade once the left summand is zero. -/
theorem CompactStep.right {U U' : Submodule K Y} (h : CompactStep S T U U') :
    CompactStep (productBlocks R S le) (productAction Q T)
      ((⊥ : Submodule K W).prod U) ((⊥ : Submodule K W).prod U') := by
  obtain ⟨L,hL⟩ := h
  refine ⟨rightRead le R S L,fun s x hx => ⟨?_,hL s x.2 hx.2⟩⟩
  change Q (σ s) x.1 - 0 ∈ (⊥ : Submodule K W)
  rw [show x.1 = 0 from hx.1,map_zero,sub_zero]
  exact Submodule.zero_mem _
end OddZeta.V3.Symplectic

#lint+ docBlameThm
