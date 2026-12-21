module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMFlag



/-! # Finite descent on twisted columns · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


open Finset
variable {Γ K I B : Type} [Group Γ] [Field K] [Fintype I] [Fintype B] [LinearOrder B]
    {r : Γ → B → K} {d : B → Γ → K} {χ : I → Γ → K}

open scoped Classical

/-- Downward closure of the support in each character block. -/
def footprint (c : I × B → K) : Finset (I × B) :=
  univ.filter fun i => ∃ j, i.2 ≤ j ∧ c (i.1,j) ≠ 0

/-- Test membership without constructing a maximum. -/
theorem support_iff (c : I × B → K) (i : I) (b : B) :
    (i,b) ∈ footprint c ↔ ∃ j, b ≤ j ∧ c (i,j) ≠ 0 := by
  simp [footprint]

omit [Fintype I] in
/-- A last nonzero entry in a block of columns. -/
theorem last {c : I × B → K} {i : I} {b : B} (h : c (i,b) ≠ 0) :
    ∃ j, c (i,j) ≠ 0 ∧ ∀ k, j < k → c (i,k) = 0 := by
  let s := univ.filter fun k => c (i,k) ≠ 0
  have hs : s.Nonempty := ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  refine ⟨s.max' hs,(mem_filter.mp (max'_mem s hs)).2,?_⟩
  intro k hk
  by_contra hc
  exact hk.not_ge (le_max' s k (mem_filter.mpr ⟨mem_univ _,hc⟩))

variable (T : Flag r d)

/-- Translation minus a scalar never increases the footprint. -/
theorem monotone (h : Γ) (z : K) (c : I × B → K) :
    footprint (difference T χ h z c) ⊆ footprint c := by
  rintro ⟨i,b⟩ hb
  rw [support_iff] at hb ⊢
  obtain ⟨j,hj,hne⟩ := hb
  by_contra! hc
  have hu := leading (χ := χ) T h z c i j (fun k hk => hc k (hj.trans hk.le))
  rw [hc j hj,mul_zero] at hu
  exact hne hu

/-- At the character of a top entry the decrease is strict. -/
theorem drops (h : Γ) (c : I × B → K) (i : I) (b : B) (hb : c (i,b) ≠ 0)
    (hc : ∀ j, b < j → c (i,j) = 0) :
    (footprint (difference T χ h (χ i h * d b h) c)).card < (footprint c).card := by
  refine card_lt_card ⟨monotone T h _ c,fun hh => ?_⟩
  obtain ⟨j,hj,hne⟩ := (support_iff _ i b).mp (hh ((support_iff c i b).mpr ⟨b,le_rfl,hb⟩))
  apply hne
  rw [leading T _ _ _ i j (fun k hk => hc k (hj.trans_lt hk))]
  rcases hj.eq_or_lt with rfl|h'
  · rw [sub_self,zero_mul]
  · rw [hc j h',mul_zero]

end OddZeta.V3.CM

#lint+ docBlameThm
