module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticStages

/-! # Solvable cuts over the simultaneous compact kernel · v3.0.0

Each flag ideal is stable against the full joint Lie algebra. A bracket
within such an ideal lowers the filtration at least one additional
step. At the final step the old operator is zero.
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

namespace Flag

variable (F : Flag R Q)

variable [CharZero K] [Fintype ι] {V : Type} [AddCommGroup V] [Module K V]
    {P : Form K V} {ρ : G →* End K V} {D : Joint P (jointLie P σ ρ)}

/-- Every filtration subspace is an ideal of the full joint tangent. -/
theorem stable_stage (br : D.bracket = jointLie.bracket) (n : ℕ) :
    D.Stable (F.stage P ρ n) := by
  intro z w hw
  refine ⟨compactKernel_stable R br _ z w hw.1,fun j x hx => ?_⟩
  rw [br,jointLie.old_bracket,map_sub,map_mul,map_mul,LinearMap.sub_apply,
    mul_apply_eq_comp,mul_apply_eq_comp]
  exact (F.level _).sub_mem (F.preserves (jointLie.old_mem z) (hw.2 j x hx))
    (hw.2 j _ (F.preserves (jointLie.old_mem z) hx))

/-- Bracketing two degree-n operators gives degree at least n+1.
At zero this uses the graded condition. At positive degree it uses
the two consecutive drops in filtration. -/
theorem next_stage (br : D.bracket = jointLie.bracket) (n : ℕ)
    (z : jointLie P σ ρ) (hz : z ∈ F.stage P ρ n) (w : jointLie P σ ρ)
    (hw : w ∈ F.stage P ρ n) : D.bracket z w ∈ F.stage P ρ (n+1) := by
  refine ⟨compactKernel_stable R br _ z w hw.1,fun j x hx => ?_⟩
  rw [br,jointLie.old_bracket]
  cases n with
  | zero =>
    exact F.lowers (jointLie.old_mem z) (jointLie.old_mem w)
      (fun i => hz.1 i (Finset.mem_univ i)) hx
  | succ n =>
    rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    apply F.down (show j + (n+1+1) ≤ j + (n+1) + (n+1) by omega)
    exact (F.level _).sub_mem (hz.2 _ _ (hw.2 j x hx)) (hw.2 _ _ (hz.2 j x hx))

/-- The entire filtration gives admissible cuts over the compact factors. -/
theorem cuts (br : D.bracket = jointLie.bracket) (n : ℕ) :
    D.Cuts g (F.stage P ρ n) := by
  induction n with
  | zero =>
    rw [F.stage_zero]
    exact compactKernel_cuts R br _
  | succ n ih =>
    exact .solvable ih (F.stable_stage br n) (F.stable_stage br (n+1)) (F.next_stage br n)

/-- At the bottom of the filtration, faithfulness forces the old
component itself to vanish. -/
theorem kill {z : jointLie P σ ρ} (hz : z ∈ F.stage P ρ F.depth) :
    jointLie.old P σ ρ z = 0 := by
  apply F.faithful
  rw [map_zero]
  ext x
  have he := hz.2 0 x (by rw [F.first]; exact Submodule.mem_top)
  rw [Nat.zero_add,F.last,Submodule.mem_bot] at he
  exact he

/-- Tangents left over after all cuts lie above the old identity. -/
theorem fibre (z : jointLie P σ ρ) (hz : z ∈ F.stage P ρ F.depth) :
    Tangent K (σ.prod ρ) (0,jointLie.compact P σ ρ z) :=
  jointLie.fibre (F.kill hz)

end Flag
end OddZeta.V3.Symplectic

#lint+ docBlameThm
