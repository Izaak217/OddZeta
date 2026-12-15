module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRow
/-! # OddZeta.SingleRowBuckets · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- A finite ordered set without three distinct increasing entries has
cardinality at most two. -/
theorem two_of_no_triple (S : Finset ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  have ht : S ⊆ {S.min' hs,S.max' hs} := by
    intro y hy
    simp only [mem_insert,mem_singleton]
    by_contra! hn
    exact h _ (min'_mem _ _) y hy _ (max'_mem _ _)
      (lt_of_le_of_ne (min'_le _ _ hy) hn.1.symm) (lt_of_le_of_ne (le_max' _ _ hy) hn.2)
  exact (card_le_card ht).trans card_le_two

/-- The residue component of a block label forces a fixed lower gap. -/
theorem modular_gap {x y D : ℕ} (hxy : x < y) (h : x%D=y%D) : x+D ≤ y := by
  have hx := Nat.div_add_mod x D
  have hy := Nat.div_add_mod y D
  have hl : x/D < y/D := by
    by_contra! h'
    have := Nat.mul_le_mul_left D h'
    omega
  have hu := Nat.mul_le_mul_left D hl
  rw [Nat.mul_succ] at hu
  omega

/-- The interval component of a block label forces a strict upper gap. -/
theorem interval_gap {x z L X : ℕ} (hx : 0 < X) (h : L*x/X = L*z/X) :
    L*z < L*x+X := by
  have h1 := Nat.lt_mul_div_succ (L*z) hx
  have h2 := Nat.div_add_mod (L*x) X
  rw [Nat.mul_succ,← h] at h1
  omega

/-- Partition into a fixed number of short intervals and residue classes.
Two entries per label suffice for a uniform bound in the block size. -/
theorem separated_count {X D L : ℕ} (hx : 0 < X) (hD : 0 < D) (hL : 0 < L)
    (S : Finset ℕ) (hs : S ⊆ Ico X (2*X))
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      x+D ≤ y → y+D ≤ z → L*z < L*x+X → False) :
    S.card ≤ 2*L*D*2 := by
  let f := fun n : ℕ => (L*n/X,n%D)
  let B := (range (2*L)) ×ˢ range D
  have hm : Set.MapsTo f (S:Set ℕ) (B:Set (ℕ × ℕ)) := by
    intro n hn
    have hu := (mem_Ico.mp (hs hn)).2
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hx).mpr ?_),
      mem_range.mpr (Nat.mod_lt n hD)⟩
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hu hL
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ B, 2 := by
      refine sum_le_sum fun b _ => two_of_no_triple _ ?_
      intro x hx' y hy z hz hxy hyz
      obtain ⟨hx',he⟩ := mem_filter.mp hx'
      obtain ⟨hy,hf⟩ := mem_filter.mp hy
      obtain ⟨hz,hg⟩ := mem_filter.mp hz
      exact h x hx' y hy z hz hxy hyz
        (modular_gap hxy (congrArg Prod.snd (he.trans hf.symm)))
        (modular_gap hyz (congrArg Prod.snd (hf.trans hg.symm)))
        (interval_gap hx (congrArg Prod.fst (he.trans hg.symm)))
    _ = _ := by simp [B]

end OddZeta.SingleRow

#lint+ docBlameThm

