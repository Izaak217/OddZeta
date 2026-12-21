module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesProduct

/-! # The old flag for many elliptic compact factors · v3.0.0

No separation of the simultaneous image is required for passing
the elliptic action to a larger genus. Each plane is kept as a
single compact factor regardless of its number of marked paths.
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

open _root_.OddZeta.V3.Symplectic.Bundle

variable [∀ i, LinearOrder (J i)] {d : Γ → Block K J} (R : Relative ρ c d)

variable {g : ℕ} (lt : 1 < g)

/-- Every plane is a genuine two-dimensional compact projection. -/
def blocks (i : I) : Smaller K (aggregate R) g where
  h := 1
  lt := lt
  W := V K
  basis := finBasisOfFinrankEq _ _ (by simp [V,Module.finrank_prod])
  form := plane K
  nd := plane_perfect
  action := compact ρ i
  sim := fun s => ⟨_,plane_sim (ρ i s)⟩
  pr := (project K (V K) (J i)).comp (LinearMap.proj i)
  read := fun _ => rfl

/-- The middle action is read linearly from the actual elliptic
projections in the joint arithmetic image. -/
theorem compact_step :
    CompactStep (blocks R lt) (diagonal K J) (layer K J 1) (layer K J 2) :=
  ⟨(diagonal K J).toLinearMap.comp (repeated K J),
    fun s _ hx i => compact_defect R i s (hx i)⟩

/-- Every marked endpoint contributes a fixed boundary grade. -/
theorem boundary_step :
    AbelianStep (aggregate R) (diagonal K J) (layer K J 0) (layer K J 1) := by
  intro s t x _ i j
  change ((part R i s (part R i t (x i)) - part R i t (part R i s (x i))).2 j).1 = 0
  rw [Prod.snd_sub,Pi.sub_apply,Prod.fst_sub,boundary,boundary,boundary,boundary,sub_self]

/-- The puncture grade is commuting even with multiple copies of
the same Tate character. -/
theorem scalar_step :
    AbelianStep (aggregate R) (diagonal K J) (layer K J 2) (layer K J 3) := by
  intro s t x hx i
  change part R i s (part R i t (x i)) - part R i t (part R i s (x i)) = 0
  rw [scalar R i t (hx i),scalar R i s (hx i),map_smul,map_smul,
    scalar R i t (hx i),scalar R i s (hx i),smul_comm,sub_self]

/-- The complete old flag for the joint elliptic representation. -/
def flag : Flag (blocks R lt) (diagonal K J) where
  faithful := diagonal_injective
  depth := 3
  level := layer K J
  first := top_unique fun _ _ _ => Submodule.mem_top
  last := bot_unique fun _ hx => funext fun i => hx i
  down := fun _ _ h _ hx i => levels_down h (hx i)
  stable := fun s n _ hx i => stable R i s n _ (hx i)
  grade j := by
    match j with
    | 0 => exact .inl (boundary_step R)
    | 1 => exact .inr (compact_step R lt)
    | 2 => exact .inl (scalar_step R)
    | _+3 =>
      left
      intro s t x hx
      have he : x = 0 := funext fun i => hx i
      rw [he,map_zero]
      exact Submodule.zero_mem _

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
