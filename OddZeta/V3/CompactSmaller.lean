module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactFrame
public import Mathlib.LinearAlgebra.Dimension.Finite

import Mathlib.Tactic.Push

/-! # Killing an old factor of smaller dimension · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
open Finset
variable {L I X : Type} [AddCommGroup L] [Module K L] [LinearOrder I]
    [AddCommGroup X] [Module K X]
variable {P : Form K V} {D : Joint P L} {S U : Submodule K L}

omit [CharZero K] in
/-- The elementary directions lift as soon as all transvections lift. -/
theorem lift_frame (F : Frame P I) (h : D.Total S) (i : Pole I) :
    ∃ x : S, D.pr x.val = F.direction i := by
  have ht : F.direction i ∈ S.map D.pr :=
    (S.map D.pr).sub_mem ((S.map D.pr).sub_mem (h _) (h _)) (h _)
  obtain ⟨w,hw,he⟩ := ht
  exact ⟨⟨w,hw⟩,he⟩

namespace Joint

/-- The projection to a smaller factor cannot see every tangent
direction of the new compact group. No simplicity premise is needed. -/
theorem smaller [Fintype I] [FiniteDimensional K X] (F : Frame P I) (nd : Perfect P)
    (h : D.Total S) (hu : D.Stable U) (q : S →ₗ[K] X)
    (kill : ∀ x : S, q x = 0 → x.val ∈ U)
    (small : finrank K X < Fintype.card (Pole I)) : D.Total U := by
  by_cases hz : ∀ x ∈ U, D.pr x = 0
  · choose v hv using lift_frame F h
    have hi : LinearIndependent K (fun i => q (v i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hn : q (∑ j, c j • v j) = 0 := by simpa only [map_sum,map_smul] using hc
      have ht := hz _ (kill _ hn)
      have hp := congrArg (F.read i) ht
      change F.read i (D.pr (S.subtype (∑ j, c j • v j))) = F.read i 0 at hp
      simp only [map_sum,map_smul,Submodule.subtype_apply,hv,smul_eq_mul,map_zero] at hp
      rw [sum_eq_single i] at hp
      · exact (mul_eq_zero.mp hp).resolve_right (F.diagonal i)
      · intro j _ hj
        rw [F.off hj,mul_zero]
      · simp
    exact (small.not_ge hi.fintype_card_le_finrank).elim
  push Not at hz
  obtain ⟨x,hx,he⟩ := hz
  exact lift hu nd hx he

end Joint

end OddZeta.V3.Compact

#lint+ docBlameThm
