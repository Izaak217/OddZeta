module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionLists
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # Counts of first and central entries at all levels · v3.0.0

Each unordered pair of different endpoints contributes twice
the genus, while a diagonal contributes the genus. Adding the two
ordered counts makes the computation uniform even on a diagonal.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Finset
open scoped Classical
open Beta (Slot)

variable {n : ℕ} {D : Type} [LinearOrder D]

/-- Number of retained punctures at the ordered pair of endpoints. -/
def count (n : ℕ) (x y : D) : ℕ :=
  ∑ r : Slot n, if Valid n (x,y,r) then 1 else 0

/-- Count at an increasing pair of endpoints. -/
theorem count_lt (hn : 3 ≤ n) {x y : D} (h : x < y) : count n x y = 2*genus n := by
  have he : Fintype.card {r : Slot n // outer r} = 2*genus n := by
    rw [← Fintype.card_congr (outerEquiv hn),Fintype.card_fin]
  rw [← he,Fintype.card_subtype]
  have hh (r : Slot n) : Valid n (x,y,r) ↔ outer r := by simp [Valid,outer,h,h.ne]
  simp only [count,hh,Finset.sum_boole,Nat.cast_id]

/-- Decreasing pairs contribute nothing to the retained array. -/
theorem count_gt {x y : D} (h : y < x) : count n x y = 0 := by
  simp [count,Valid,h.ne',not_lt_of_ge h.le]

/-- Count at a single diagonal. -/
theorem count_eq (hn : 3 ≤ n) (x : D) : count n x x = genus n := by
  have he : Fintype.card {r : Slot n // inner r} = genus n := by
    rw [← Fintype.card_congr (innerEquiv hn),Fintype.card_fin]
  rw [← he,Fintype.card_subtype]
  have hh (r : Slot n) : Valid n (x,x,r) ↔ inner r := by simp [Valid,inner]
  simp only [count,hh,Finset.sum_boole,Nat.cast_id]

/-- Adding the two ordered counts is uniform on all endpoint pairs. -/
theorem count_add (hn : 3 ≤ n) (x y : D) : count n x y + count n y x = 2*genus n := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [count_lt hn h,count_gt h,add_zero]
  · rw [count_eq hn,two_mul]
  · rw [count_gt h,count_lt hn h,zero_add]

/-- There are genus times the square of the number of endpoints
independent puncture slots at either parity. -/
theorem card_pole [Fintype D] (hn : 3 ≤ n) :
    Fintype.card (Pole n D) = (n-1)/2 * (Fintype.card D)^2 := by
  have hh : Fintype.card (Pole n D) = ∑ x : D, ∑ y : D, count n x y := by
    rw [Fintype.card_subtype,← Nat.cast_id (Finset.card _),Finset.natCast_card_filter]
    simp only [Fintype.sum_prod_type,count]
  have he : Fintype.card (Pole n D) = ∑ x : D, ∑ y : D, count n y x :=
    hh.trans Finset.sum_comm
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  conv_lhs => rw [two_mul]; lhs; rw [hh]
  conv_lhs => rhs; rw [he]
  simp only [← Finset.sum_add_distrib,count_add hn,sum_const,card_univ,smul_eq_mul,genus]
  ring

variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)]

/-- The selected first and central coordinates have the same rank
formula at every integral level at least three. -/
theorem card_affine (hq : ∀ i, 3 ≤ q i) :
    Fintype.card (Affine q J) =
      ∑ i, (q i-1)/2 * ((Fintype.card (J i))^2 + 2 * Fintype.card (J i)) := by
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_prod,card_compact,card_pole (hq i)]
  ring
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
