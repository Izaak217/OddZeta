module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSpace

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Triangular coordinate counts · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Symplectic Finset
variable (I : Type) [LinearOrder I] [Fintype I]

/-- Twice the number of unordered pairs with diagonal. -/
theorem twice_card :
    2 * Fintype.card (Pole I) = (Fintype.card I)^2 + Fintype.card I := by
  have hh : Fintype.card (Pole I) = ∑ x : I, ∑ y : I, if x ≤ y then 1 else 0 := by
    rw [Fintype.card_subtype,← Nat.cast_id (Finset.card _),Finset.natCast_card_filter]
    simp only [Fintype.sum_prod_type]
  have he : Fintype.card (Pole I) = ∑ x : I, ∑ y : I, if y ≤ x then 1 else 0 :=
    hh.trans Finset.sum_comm
  have hv (x y : I) : (if x ≤ y then 1 else 0 : ℕ) + (if y ≤ x then 1 else 0) =
      1 + if x = y then 1 else 0 := by
    rcases lt_trichotomy x y with h|h|h
    · simp [h.le,not_le.mpr h,h.ne]
    · simp [h]
    · simp [h.le,not_le.mpr h,h.ne']
  calc
    _ = (∑ x : I, ∑ y : I, if x ≤ y then 1 else 0) +
        (∑ x : I, ∑ y : I, if y ≤ x then 1 else 0) := by rw [← hh,← he,two_mul]
    _ = ∑ x : I, ∑ y : I, (1 + if x = y then 1 else 0) := by
      simp only [← Finset.sum_add_distrib,hv]
    _ = _ := by simp [Finset.sum_add_distrib]; ring

/-- Number of compact directions in genus g. -/
theorem symp_dim {g : ℕ} (h : Fintype.card I = 2*g) :
    Fintype.card (Pole I) = g*(2*g+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_card,h]
  ring

/-- Even the additional similitude direction in a smaller genus fits. -/
theorem smaller_dim {g h : ℕ} (hl : h < g) :
    h*(2*h+1)+1 < g*(2*g+1) := by
  nlinarith [Nat.mul_le_mul (show h+1 ≤ g from hl) (show h+1 ≤ g from hl)]

end OddZeta.V3.Compact

#lint+ docBlameThm
