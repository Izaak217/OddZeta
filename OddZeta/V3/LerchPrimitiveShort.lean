module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every subset of maximal orders inherits the numerical cutoff · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {p M e : ℕ} {S T : Finset ℕ} {n : ℕ → ℕ}

/-- The lcm of all orders is bounded by that of a chosen subset times
one large factor for each omitted order. -/
theorem lcm_subset_product (hm : ∀ m ∈ S, 0 < m) (hn : ∀ m ∈ S, m ≤ n m)
    (h : T ⊆ S) : S.lcm id ≤ T.lcm id * ∏ m ∈ S \ T, n m := by
  have ht : 0 < T.lcm id :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun m h' => (hm _ (h h')).ne')
  have hp : 0 < ∏ m ∈ S \ T, m :=
    prod_pos fun m h' => hm _ (mem_sdiff.mp h').1
  refine (Nat.le_of_dvd (Nat.mul_pos ht hp) ?_).trans ?_
  · apply Finset.lcm_dvd
    intro m h'
    by_cases hu : m ∈ T
    · exact dvd_mul_of_dvd_left (Finset.dvd_lcm hu) _
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_sdiff.mpr ⟨h', hu⟩)) _
  · apply Nat.mul_le_mul_left
    exact prod_le_prod fun m h' => hn m (mem_sdiff.mp h').1

/-- Every subset satisfies the same strict shortness test with its own
lcm. In particular both singleton and pair tests are justified. -/
theorem short_subset (hm : ∀ m ∈ S, 0 < m) (hn : ∀ m ∈ S, m ≤ n m)
    (h : T ⊆ S) (hs : Short p (S.lcm id) (∏ m ∈ S, n m)) :
    Short p (T.lcm id) (∏ m ∈ T, n m) := by
  have ht := lcm_subset_product hm hn h
  have bound (a b : ℕ) (hh : a * (∏ m ∈ S, n m) < b * S.lcm id) :
      a * (∏ m ∈ T, n m) < b * T.lcm id := by
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (∏ m ∈ S \ T, n m))
    rw [mul_assoc, mul_comm (∏ m ∈ T, n m), prod_sdiff h, mul_assoc]
    exact hh.trans_le (Nat.mul_le_mul_left b ht)
  exact ⟨bound _ _ hs.1, fun h3 => bound _ _ (hs.2 h3)⟩

/-- The precise constraints on the period imposed by a maximal frequency. -/
abbrev Cutoff (p M e : ℕ) : Prop :=
  ∃ g : ℕ, 0 < g ∧ g ∣ 2 * M ∧ g.Coprime e ∧ 8 * e < 25 * g ∧ (3 ≤ p → 3 * e < 8 * g)

/-- The numerical constraints before projecting to any subset. -/
theorem short_all (hm : 0 < M) (he : 0 < e) (h : Cutoff p M e)
    {a : ℕ} (hd : a ∣ e) : Short p M a := by
  obtain ⟨g, _, hgd, _, h₁, h₂⟩ := h
  have ha := Nat.le_of_dvd he hd
  have hg := Nat.le_of_dvd (show 0 < 2 * M by omega) hgd
  exact ⟨by omega, fun hp => by have := h₂ hp; omega⟩


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
