module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMFootprint



/-! # Separating the signed powers over mixed Tate coefficients · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


open Finset
variable {Γ K I B : Type} [Group Γ] [Field K] [Fintype I] [Fintype B] [LinearOrder B]
    {r : Γ → B → K} {d : B → Γ → K} {χ : I → Γ → K}

open scoped Classical
open Period

/-- Distinct blocks have no common character after any of the indicated twists. -/
def Separate (H : Subgroup Γ) (χ : I → Γ → K) (d : B → Γ → K) : Prop :=
  ∀ i j, i ≠ j → ∀ b k, ∃ h ∈ H, χ i h * d b h ≠ χ j h * d k h

variable (T : Flag r d) {H : Subgroup Γ}

include T in
/-- Spanning of a direct sum of twists of an arbitrary triangular
representation. Choose a translate separating just two leading
coefficients, without assuming a simultaneous separating element. -/
theorem cyclic (old : Cyclic H r) (mult : ∀ i g h, χ i (g*h) = χ i g * χ i h)
    (nz : ∀ i g, χ i g ≠ 0) (sep : Separate H χ d) :
    Cyclic H (row r χ) := by
  rw [Cyclic,total_iff]
  intro c
  induction c using WellFounded.induction (measure fun a : I × B → K => (footprint a).card).wf with
  | h c rec =>
    intro hc x
    obtain ⟨i,b⟩ := x
    by_contra hb
    obtain ⟨u,hu,hmax⟩ := last hb
    have single (j : I) (hne : j ≠ i) (k : B) : c (j,k) = 0 := by
      by_contra hk
      obtain ⟨v,hv,hvmax⟩ := last hk
      obtain ⟨g,hg,hsep⟩ := sep j i hne v u
      let z := χ i g * d u g
      have hzero : difference T χ g z c (j,v) = 0 := by
        refine rec _ (drops T g c i u hu hmax) ?_ (j,v)
        intro a
        rw [evaluate T mult, hc ⟨a.val*g,H.mul_mem a.property hg⟩,hc a,mul_zero,sub_zero]
      rw [leading T g z c j v hvmax] at hzero
      exact (mul_ne_zero (sub_ne_zero.mpr hsep) hv) hzero
    apply hb
    refine (total_iff _).mp old (fun k => c (i,k)) ?_ b
    intro g
    have hx := hc g
    rw [Fintype.sum_prod_type, sum_eq_single i] at hx
    · apply (mul_eq_zero.mp (show χ i g.val * ∑ j, c (i,j) * r g.val j = 0 from ?_)).resolve_left
      · exact nz i g.val
      rw [Finset.mul_sum,← hx]
      refine sum_congr rfl fun k _ => ?_
      exact mul_left_comm _ _ _
    · intro j _ hj
      simp [single j hj]
    · simp

end OddZeta.V3.CM

#lint+ docBlameThm
