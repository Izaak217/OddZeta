module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionLayers
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-! # Refining an arbitrary triangular Tate representation · v3.0.0

Entries of a strictly lower triangular increment are ordered first
by their row and then by their column in reverse order. Multiplying
by a second strictly lower triangular matrix advances this order.
Bi-multiplication by lower triangular matrices acts on the surviving
entry through the two diagonal entries.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

namespace Triangular

open Finset

variable {K : Type} [Field K] {n : ℕ}

/-- The ordered position of a matrix entry. -/
def position (i j : Fin n) : ℕ := i.val*n + (n-1-j.val)

/-- A smaller row gives a smaller position, independently of columns. -/
theorem earlier {i k : Fin n} (h : k < i) (j l : Fin n) :
    position k l < position i j := by
  calc
    _ < k.val*n+n := Nat.add_lt_add_left (by omega) _
    _ = (k.val+1)*n := (Nat.succ_mul k.val n).symm
    _ ≤ i.val*n := Nat.mul_le_mul_right n h
    _ ≤ _ := Nat.le_add_right _ _

/-- Within a row a larger column gives a smaller position. -/
theorem rightward (i : Fin n) {j k : Fin n} (h : j < k) :
    position i k < position i j := by
  unfold position
  omega

/-- Positions never repeat. -/
theorem injective : Function.Injective (fun p : Fin n × Fin n => position p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  change position i j = position k l at he
  rcases lt_trichotomy i k with h|rfl|h
  · exact False.elim ((earlier h l j).ne he)
  · unfold position at he
    have hj : j.val = l.val := by omega
    exact Prod.ext rfl (Fin.ext hj)
  · exact False.elim ((earlier h j l).ne he.symm)

/-- The weight assigned to any position that occurs. -/
def weight (w : Fin n → ℤ) : ℕ → ℤ :=
  Function.extend (fun p : Fin n × Fin n => position p.1 p.2)
    (fun p => w p.1 - w p.2) (fun _ => 0)

/-- On an existing entry this is its row weight minus its column weight. -/
theorem weight_position (w : Fin n → ℤ) (i j : Fin n) :
    weight w (position i j) = w i - w j :=
  injective.extend_apply _ _ (i,j)

/-- Strictly lower increments with every earlier entry removed. -/
def layer (K : Type) [Field K] (n d : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {a | ∀ i j, i ≤ j ∨ position i j < d → a i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j h
    rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]
  smul_mem' := by
    intro t a ha i j h
    rw [Matrix.smul_apply, ha i j h, smul_zero]

/-- Passing to the next entry decreases the space. -/
theorem down (d : ℕ) : layer K n (d+1) ≤ layer K n d := by
  intro a ha i j h
  exact ha i j (h.imp_right Nat.lt_succ_of_lt)

/-- All entries have disappeared after at most n squared stages. -/
theorem final : layer K n (n*n) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  rw [Submodule.mem_bot]
  ext i j
  apply ha i j
  right
  calc
    _ < i.val*n+n := Nat.add_lt_add_left (by omega) _
    _ = (i.val+1)*n := (Nat.succ_mul i.val n).symm
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

/-- A product of two strictly lower increments vanishes one layer deeper. -/
theorem product {d : ℕ} {a b : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ layer K n d) (hb : b ∈ layer K n 0) : a*b ∈ layer K n (d+1) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases hk : k ≤ j
  · rw [hb k j (.inl hk), mul_zero]
  have hj := lt_of_not_ge hk
  have hz : i ≤ k ∨ position i k < d := by
    rcases h with h|h
    · exact Or.inl (h.trans hj.le)
    · exact Or.inr (lt_of_lt_of_le (rightward i hj) (Nat.le_of_lt_succ h))
  rw [ha i k hz, zero_mul]

/-- Bi-multiplication by triangular matrices on one graded entry. -/
theorem leading {d : ℕ} {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ layer K n d)
    (b c : Matrix (Fin n) (Fin n) K) (hb : ∀ i k, i < k → b i k = 0)
    (hc : ∀ i k, i < k → c i k = 0) (i j : Fin n) (h : i ≤ j ∨ position i j < d+1) :
    (b*a*c) i j = b i i * a i j * c j j := by
  have hz (k l : Fin n) (hk : k ≤ i) (hl : j ≤ l)
      (hne : k < i ∨ j < l) : a k l = 0 := by
    apply ha k l
    rcases h with h|h
    · exact Or.inl ((hk.trans h).trans hl)
    right
    apply lt_of_lt_of_le _ (Nat.le_of_lt_succ h)
    rcases hk.eq_or_lt with rfl|hki
    · exact rightward _ (hne.resolve_left (lt_irrefl _))
    · exact earlier hki _ _
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
    intro k _ hki
    rcases lt_or_gt_of_ne hki with hki|hik
    · rw [hz k j hki.le le_rfl (.inl hki), mul_zero]
    · rw [hb _ _ hik, zero_mul]
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with hlj|hjl
    · rw [hc _ _ hlj, mul_zero]
    have he : (b*a) i l = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro k _
      rcases le_or_gt k i with hk|hk
      · rw [hz k l hk hjl.le (.inr hjl), mul_zero]
      · rw [hb _ _ hk, zero_mul]
    rw [he, zero_mul]

end Triangular

end OddZeta.V3.Beta

#lint+ docBlameThm
