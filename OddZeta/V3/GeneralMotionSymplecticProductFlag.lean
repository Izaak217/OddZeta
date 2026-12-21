module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticProductRead

/-! # Concatenation of complete old flags · v3.0.0

First pass down the left flag, then down the right flag. The original
arithmetic image need not contain a direct product of the individual
images.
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

/-- A commuting quotient of the left summand remains commuting. -/
theorem AbelianStep.left {U U' : Submodule K W} (h : AbelianStep σ Q U U') :
    AbelianStep (σ.prod τ) (productAction Q T) (U.prod ⊤) (U'.prod ⊤) :=
  fun s t x hx => ⟨h s t x.1 hx.1,Submodule.mem_top⟩

/-- A commuting quotient of the right summand remains commuting. -/
theorem AbelianStep.right {U U' : Submodule K Y} (h : AbelianStep τ T U U') :
    AbelianStep (σ.prod τ) (productAction Q T)
      ((⊥ : Submodule K W).prod U) ((⊥ : Submodule K W).prod U') := by
  intro s t x hx
  refine ⟨?_,h s t x.2 hx.2⟩
  change Q (σ s * σ t - σ t * σ s) x.1 ∈ (⊥ : Submodule K W)
  rw [show x.1 = 0 from hx.1,map_zero]
  exact Submodule.zero_mem _

namespace Flag

variable (F : Flag R Q) (H : Flag S T)

/-- Every term beyond the length of a flag is zero. -/
theorem beyond {n : ℕ} (h : F.depth ≤ n) : F.level n = ⊥ :=
  bot_unique ((F.down h).trans F.last.le)

/-- The concatenated stage in the product system. -/
def merge (n : ℕ) : Submodule K (W × Y) :=
  (F.level n).prod (H.level (n-F.depth))

/-- The descending property of the concatenated terms. -/
theorem merge_down : Antitone (F.merge H) := by
  intro i j hij x hx
  exact ⟨F.down hij hx.1,H.down (Nat.sub_le_sub_right hij _) hx.2⟩

/-- Every quotient in the concatenation is an allowed quotient. -/
theorem merge_grade (j : ℕ) :
    AbelianStep (σ.prod τ) (productAction Q T) (F.merge H j) (F.merge H (j+1)) ∨
    CompactStep (productBlocks R S le) (productAction Q T)
      (F.merge H j) (F.merge H (j+1)) := by
  unfold merge
  by_cases h : j < F.depth
  · rw [Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le h,H.first]
    exact (F.grade j).imp AbelianStep.left (CompactStep.left le)
  · have he : F.depth ≤ j := Nat.le_of_not_lt h
    rw [F.beyond he,F.beyond (Nat.le_succ_of_le he),Nat.succ_sub he]
    exact (H.grade (j-F.depth)).imp AbelianStep.right (CompactStep.right le)

/-- Concatenate the flags of two coefficient systems on the same
arithmetic group. This applies also to repeated compact factors. -/
def productFlag : Flag (productBlocks R S le) (productAction Q T) where
  faithful := productAction_injective F.faithful H.faithful
  depth := F.depth + H.depth
  level := F.merge H
  first := by
    rw [merge,Nat.zero_sub,F.first,H.first]
    exact top_unique fun _ _ => ⟨Submodule.mem_top,Submodule.mem_top⟩
  last := by
    rw [merge,F.beyond (Nat.le_add_right _ _),Nat.add_sub_cancel_left,H.last]
    apply bot_unique
    intro x hx
    change x = 0
    exact Prod.ext hx.1 hx.2
  down := F.merge_down H
  stable := fun s _ x hx => ⟨F.stable s _ x.1 hx.1,H.stable s _ x.2 hx.2⟩
  grade := F.merge_grade le H

end Flag
end OddZeta.V3.Symplectic

#lint+ docBlameThm
