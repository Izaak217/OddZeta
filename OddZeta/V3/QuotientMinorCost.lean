module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # OddZeta.V3.QuotientMinorCost · v3.0.0

Uniform quotients §4.2. Both multiplicity choices, all row costs and
strict minimality for every positive weight w = 1 + v_ℓ(h).
-/

@[expose] public section

namespace OddZeta.V3.Quotient.Minor

open Finset

/-- The floor and ceiling multiplicities for order s and constant-row count δ. -/
structure Split (s δ u v : ℕ) : Prop where
  /-- The order in the uniform theorem starts at four. -/
  order : 4 ≤ s
  /-- At most one constant observation is included. -/
  one : δ ≤ 1
  /-- The sum of the prescribed local orders. -/
  total : u + v = s - 2 + δ
  /-- The first order is the smaller of the two. -/
  left : u ≤ v
  /-- The imbalance is at most one. -/
  right : v ≤ u + 1

variable {s δ u v w : ℕ}

/-- The explicit exponents from the uniform construction satisfy the split conditions. -/
theorem balanced (hs : 4 ≤ s) (hδ : δ ≤ 1) :
    Split s δ ((s - 2 + δ) / 2) ((s - 2 + δ + 1) / 2) :=
  ⟨hs, hδ, by omega, by omega, by omega⟩

/-- Rows of the two frequency blocks and the optional constant block. -/
abbrev Row (a b δ : ℕ) := Fin a ⊕ Fin b ⊕ Fin δ

/-- Restrict to the lowest s−u and s−v powers, keeping the constant when present. -/
def includeRows (s δ u v : ℕ) : Row (s - u) (s - v) δ ↪ Row s s δ :=
  (Fin.castLEEmb (Nat.sub_le s u)).sumMap
    ((Fin.castLEEmb (Nat.sub_le s v)).sumMap (.refl _))

/-- The candidate minimum set of rows in the full observation space. -/
def chosen (s δ u v : ℕ) : Finset (Row s s δ) :=
  univ.map (includeRows s δ u v)

/-- The number of selected rows is exactly the number of filtered observations. -/
theorem chosen_card (h : Split s δ u v) : (chosen s δ u v).card = s + 2 := by
  obtain ⟨_, _, _, _, _⟩ := h
  simp [chosen, Row]
  omega

/-- Valuation of each factored row, including the distinct constant cost. -/
def cost (s δ u v w : ℕ) : Row s s δ → ℕ
  | .inl i => u + i.val * w
  | .inr (.inl i) => v + i.val * w
  | .inr (.inr _) => s - 1

/-- Largest permitted cost among selected rows. -/
def cutoff (s u w : ℕ) : ℕ := u + (s - 1 - u) * w

/-- All retained rows have cost at most the cutoff. -/
theorem chosen_le (h : Split s δ u v) (hw : 1 ≤ w) {i : Row s s δ}
    (hi : i ∈ chosen s δ u v) : cost s δ u v w i ≤ cutoff s u w := by
  obtain ⟨hos, hd, ht, hl, hr⟩ := h
  obtain ⟨i, _, rfl⟩ := mem_map.mp hi
  unfold cutoff
  rcases i with i|i|i
  · change u + i.val * w ≤ _
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · change v + i.val * w ≤ _
    rcases show v = u ∨ v = u + 1 by omega with he|he
    · subst v
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · have hlt := Nat.mul_le_mul_right w (show i.val + 1 ≤ s - 1 - u by omega)
      rw [Nat.add_mul, Nat.one_mul] at hlt
      omega
  · change s - 1 ≤ _
    have hle := Nat.mul_le_mul_left (s - 1 - u) hw
    rw [Nat.mul_one] at hle
    omega

/-- Every omitted row is strictly more expensive, even when w = 1. -/
theorem omitted_gt (h : Split s δ u v) (hw : 1 ≤ w) {i : Row s s δ}
    (hi : i ∉ chosen s δ u v) : cutoff s u w < cost s δ u v w i := by
  obtain ⟨hos, hd, ht, hl, hr⟩ := h
  unfold cutoff
  rcases i with i|i|i
  · have hge : s - u ≤ i.val := by
      by_contra! hlt
      exact hi (mem_map.mpr ⟨.inl ⟨_, hlt⟩, mem_univ _, rfl⟩)
    change _ < u + i.val * w
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hw) _
  · have hge : s - v ≤ i.val := by
      by_contra! hlt
      exact hi (mem_map.mpr ⟨.inr (.inl ⟨_, hlt⟩), mem_univ _, rfl⟩)
    change _ < v + i.val * w
    rcases show v = u ∨ v = u + 1 by omega with he|he
    · rw [he]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hw) _
    · have hle := Nat.mul_le_mul_right w (show s - 1 - u ≤ i.val by omega)
      omega
  · exact (hi (mem_map.mpr ⟨.inr (.inr i), mem_univ _, rfl⟩)).elim

/-- The selected subset is the unique cheapest subset of cardinality s+2. -/
theorem unique_cheapest (h : Split s δ u v) (hw : 1 ≤ w) {T : Finset (Row s s δ)}
    (hT : T.card = s + 2) (hne : T ≠ chosen s δ u v) :
    ∑ i ∈ chosen s δ u v, cost s δ u v w i < ∑ i ∈ T, cost s δ u v w i := by
  let S := chosen s δ u v
  let f := cost s δ u v w
  let m := cutoff s u w
  have he : S.card = T.card := (chosen_card h).trans hT.symm
  have ht : (T \ S).Nonempty := sdiff_nonempty.mpr (fun hs =>
    hne (eq_of_subset_of_card_le hs he.le))
  have hle : ∑ i ∈ S \ T, f i ≤ (S \ T).card • m :=
    sum_le_card_nsmul _ _ _ fun _ hi => chosen_le h hw (mem_sdiff.mp hi).1
  have hlt : ∑ _i ∈ T \ S, m < ∑ i ∈ T \ S, f i :=
    sum_lt_sum_of_nonempty ht fun _ hi => omitted_gt h hw (mem_sdiff.mp hi).2
  rw [sum_const, ← card_sdiff_comm he] at hlt
  change ∑ i ∈ S, f i < ∑ i ∈ T, f i
  rw [← sum_inter_add_sum_sdiff S T f, ← sum_inter_add_sum_sdiff T S f, inter_comm T S]
  exact Nat.add_lt_add_left (hle.trans_lt hlt) _

end OddZeta.V3.Quotient.Minor

#lint+ docBlameThm
