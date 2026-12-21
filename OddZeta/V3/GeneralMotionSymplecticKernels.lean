module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticCode
public import OddZeta.V3.CompactTangent

/-! # Successive kernels of the smaller compact actions · v3.0.0

Kill the old compact projections one at a time. Each step reads its
own upper triangle and multiplier and allows arbitrary overlap with
other factors.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {g : ℕ} {ι V : Type} [AddCommGroup V] [Module K V]
    {P : Form K V} {ρ : G →* End K V} [CharZero K] {D : Joint P (jointLie P σ ρ)}
    (R : ι → Smaller K σ g)

/-- All joint tangents vanishing in a specified list of old compact factors. -/
def compactKernel (P : Form K V) (ρ : G →* End K V) (s : Finset ι) :
    Submodule K (jointLie P σ ρ) where
  carrier := {z | ∀ i ∈ s, (R i).pr (jointLie.old P σ ρ z) = 0}
  zero_mem' := fun _ _ => by rw [map_zero,map_zero]
  add_mem' hx hy := fun i hi => by rw [map_add,map_add,hx i hi,hy i hi,add_zero]
  smul_mem' a _ hx := fun i hi => by rw [map_smul,map_smul,hx i hi,smul_zero]

/-- Each partial compact kernel is a Lie ideal of the joint tangent. -/
theorem compactKernel_stable (br : D.bracket = jointLie.bracket)
    (s : Finset ι) : D.Stable (compactKernel R P ρ s) := by
  intro x y hy i hi
  rw [br,(R i).old_comm,hy i hi,Compact.comm,mul_zero,zero_mul,sub_zero]

/-- Kill any finite list of smaller compact projections without losing
the lifts of the new directions. -/
theorem compactKernel_cuts (br : D.bracket = jointLie.bracket)
    (s : Finset ι) : D.Cuts g (compactKernel R P ρ s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : compactKernel R P ρ ∅ = ⊤ := by
      apply top_unique
      intro z _ i hi
      exact False.elim (Finset.notMem_empty _ hi)
    rw [he]
    exact .start
  | @insert i s _ ih =>
    obtain ⟨u,v,hv⟩ := (R i).form.nonzero
    let L := ((R i).code u v).comp ((R i).pr.comp (jointLie.old P σ ρ))
    refine .compact ih (compactKernel_stable R br _) (R i).lt (R i).code_dim.le
      (L.comp (compactKernel R P ρ s).subtype) ?_
    intro z hz j hj
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      exact (R i).code_zero hv (jointLie.old_tangent z.val) hz
    · exact z.property j h
end OddZeta.V3.Symplectic

#lint+ docBlameThm
