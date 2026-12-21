module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticStages
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Abel

/-! # Actual derived subgroups of an old solvable profile · v3.0.0

Arithmetic commutators lower a flag with no compact grades.
The argument takes place in the group itself, before taking any
algebraic closure or Lie algebra.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical commutatorElement

variable {Γ K A B W ι : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup W] [Module K W] {σ : Γ →* A} {Q : A →ₐ[K] End K W}
    {R : ι → Smaller K σ 0}

namespace Flag

variable (F : Flag R Q)

/-- Group elements whose deviation from the identity lowers the
flag by the indicated depth. -/
def drops (n : ℕ) : Subgroup Γ where
  carrier := {s | ∀ j, ∀ x ∈ F.level j, Q (σ s - 1) x ∈ F.level (j+n)}
  one_mem' := by
    intro j x _
    rw [map_one,sub_self,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  mul_mem' := by
    intro s t hs ht j x hx
    have e : σ (s*t) - 1 = (σ s-1)*σ t + (σ t-1) := by
      rw [map_mul,sub_mul,one_mul]
      abel
    rw [e,map_add,map_mul,LinearMap.add_apply,mul_apply_eq_comp]
    exact (F.level _).add_mem (hs j _ (F.stable t j x hx)) (ht j x hx)
  inv_mem' := by
    intro s hs j x hx
    have e : σ s⁻¹ - 1 = -((σ s-1)*σ s⁻¹) := by
      rw [sub_mul,one_mul,← map_mul,mul_inv_cancel,map_one,neg_sub]
    rw [e,map_neg,map_mul,LinearMap.neg_apply,mul_apply_eq_comp]
    exact (F.level _).neg_mem (hs j _ (F.stable s⁻¹ j x hx))

/-- Every arithmetic element preserves the original filtration. -/
theorem drops_zero (s : Γ) : s ∈ F.drops 0 := by
  intro j x hx
  rw [map_sub,map_one,LinearMap.sub_apply,one_apply_eq_self]
  exact (F.level j).sub_mem (F.stable s j x hx) hx

/-- The additive commutator of two elements of the same depth
has at least one more step of filtration loss. -/
theorem comm_drop {n : ℕ} {s t : Γ} (hs : s ∈ F.drops n) (ht : t ∈ F.drops n)
    {j : ℕ} {x : W} (hx : x ∈ F.level j) :
    Q (σ s * σ t - σ t * σ s) x ∈ F.level (j+(n+1)) := by
  cases n with
  | zero =>
    exact F.lowers (Submodule.subset_span ⟨s,rfl⟩) (Submodule.subset_span ⟨t,rfl⟩)
      (fun i => (Nat.not_lt_zero _ (R i).lt).elim) hx
  | succ n =>
    have e : σ s * σ t - σ t * σ s =
        (σ s-1)*(σ t-1) - (σ t-1)*(σ s-1) := by
      simp only [sub_mul,mul_sub,one_mul,mul_one]
      abel
    rw [e,map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    apply F.down (show j+(n+1+1) ≤ j+(n+1)+(n+1) by omega)
    exact (F.level _).sub_mem (hs _ _ (ht j x hx)) (ht _ _ (hs j x hx))

/-- One actual group commutator increases the depth as well. -/
theorem drops_comm (n : ℕ) : ⁅F.drops n,F.drops n⁆ ≤ F.drops (n+1) := by
  apply Subgroup.commutator_le.mpr
  intro s hs t ht j x hx
  have he : σ ⁅s,t⁆ - 1 = (σ s*σ t - σ t*σ s)*σ (s⁻¹*t⁻¹) := by
    rw [sub_mul,← map_mul,← map_mul,← map_mul,← map_mul]
    simp [commutatorElement_def,mul_assoc]
  rw [he,map_mul,mul_apply_eq_comp]
  exact F.comm_drop hs ht (F.stable _ _ _ hx)

end Flag
end OddZeta.V3.Symplectic

#lint+ docBlameThm
