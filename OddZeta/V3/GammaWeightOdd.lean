module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact odd subspace and both small denominators · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

open Character.Distribution Submodule

variable {N : ℕ}

/-- Odd functions on the unit group, over the rational numbers. -/
def oddSpace (N : ℕ) : Submodule ℚ ((ZMod N)ˣ → ℚ) where
  carrier := {x | ∀ u, x (-u) = -x u}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {x y} hx hy u ↦ by
    simp only [Pi.add_apply,hx u,hy u,neg_add]
  smul_mem' := fun r x hx u ↦ by
    simp only [Pi.smul_apply,hx u,smul_neg]

/-- If inversion by the sign fixes the unit group, the odd space vanishes. -/
theorem odd_zero (hs : (-1 : ZMod N) = 1) : oddSpace N = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  funext u
  have hu : -u = u := by
    apply Units.ext
    rw [Units.val_neg,← neg_one_mul u.val,hs,one_mul]
  have h : f (-u) = -f u := hf u
  rw [hu] at h
  change f u = 0
  linarith

variable [NeZero N]

/-- Every normalized Gamma weight belongs to the odd space. -/
theorem odd_le :
    span ℚ (Set.range (weight (N := N))) ≤ oddSpace N :=
  fun _ hx u ↦ span_odd hx u

/-- The rank formula extends to the two degenerate levels by integer division. -/
theorem rank_all :
    Module.finrank ℚ (span ℚ (Set.range (weight (N := N)))) = N.totient / 2 := by
  by_cases hn : 3 ≤ N
  · exact rank hn
  have hp := NeZero.pos N
  have hs : (-1 : ZMod N) = 1 := by
    rcases (show N = 1 ∨ N = 2 by omega) with rfl|rfl <;> decide
  have he := eq_bot_iff.mpr (odd_le.trans (odd_zero hs).le)
  rw [he,finrank_bot]
  rcases (show N = 1 ∨ N = 2 by omega) with rfl|rfl <;> decide

/-- The full span is the space of odd rational functions, including every
imprimitive line and the zero spaces at the two smallest levels. -/
theorem span_eq_odd :
    span ℚ (Set.range (weight (N := N))) = oddSpace N := by
  by_cases hs : (-1 : ZMod N) = 1
  · exact le_antisymm odd_le ((odd_zero hs).le.trans bot_le)
  let T : oddSpace N →ₗ[ℚ] (Half N → ℚ) :=
    LinearMap.pi (fun a ↦ (LinearMap.proj (rep a)).comp (oddSpace N).subtype)
  have hi : Function.Injective T := by
    intro f g he
    have hf (a : Half N) : f.val (rep a) = g.val (rep a) := congrFun he a
    apply Subtype.ext
    funext u
    obtain ⟨⟨i,a⟩,rfl⟩ := signed_surjective hs u
    cases i
    · exact hf a
    · change f.val (-rep a) = g.val (-rep a)
      rw [f.property (rep a),g.property (rep a),hf]
  apply Submodule.eq_of_le_of_finrank_le odd_le
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at h
  rw [rank_all]
  have hc := half_card hs
  omega

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
