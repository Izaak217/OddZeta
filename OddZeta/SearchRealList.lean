module

import Batteries.Tactic.Lint
public import OddZeta.SearchList
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRealList · v0.3.1

Integer implementation and uniform constants for arbitrary real dyadic endpoints.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

/-- The count bound can absorb the finite initial range. This assertion
does not say that the computed list is complete in that range. -/
theorem denominator_bound : ∃ K : ℕ, ∀ X : ℕ, (denominatorList X).card ≤ K := by
  obtain ⟨K,hK⟩ := denominator_card
  obtain ⟨T,hT⟩ := eventually_atTop.mp hK
  refine ⟨max K ((range T).sup fun x => (denominatorList x).card),?_⟩
  intro X
  rcases lt_or_ge X T with h | h
  · exact le_max_of_le_right (le_sup (f := fun x => (denominatorList x).card) (mem_range.mpr h))
  · exact le_max_of_le_left (hT X h)

/-- The real block is represented by clipping a single integer block
at its upper endpoint. -/
noncomputable def realList (X : ℝ) : Finset (ℕ × ℕ) :=
  (denominatorList ⌈X⌉₊).filter (fun z => (z.1:ℝ) < 2*X)

/-- No loss of points or of equality at the left endpoint. -/
theorem realList_spec :
    ∀ᶠ X : ℝ in atTop, ∀ n N : ℕ, (n,N) ∈ realList X ↔
      X ≤ n ∧ (n:ℝ) < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp denominator_spec
  filter_upwards [eventually_ge_atTop (T:ℝ)] with X hx
  have h := hT ⌈X⌉₊ (Nat.cast_le.mp (hx.trans (Nat.le_ceil _)))
  intro n N
  rw [realList, mem_filter, h, Nat.ceil_le]
  constructor
  · rintro ⟨⟨h₁,_,ha⟩,h₂⟩
    exact ⟨h₁,h₂,ha⟩
  · rintro ⟨h₁,h₂,ha⟩
    have hu : (n:ℝ) < 2*(⌈X⌉₊:ℝ) :=
      h₂.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
    exact ⟨⟨h₁,by exact_mod_cast hu,ha⟩,h₂⟩

/-- A single absolute constant controls all clipped real blocks. -/
theorem realList_bound : ∃ K : ℕ, ∀ X : ℝ, (realList X).card ≤ K := by
  obtain ⟨K,hK⟩ := denominator_bound
  exact ⟨K,fun X => (card_filter_le _ _).trans (hK ⌈X⌉₊)⟩

/-- Uniform real dyadic separation for the mathematical points at every
positive scale. The finite initial scales use integrality of the distance. -/
theorem true_separation_real : ∃ δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 0 < X → ∀ n N m M : ℕ,
    X ≤ n → (n:ℝ) < 2*X → n ≤ N → N < 3*n → (qmin n N:ℚ) ≤ limit n N →
    X ≤ m → (m:ℝ) < 2*X → m ≤ M → M < 3*m → (qmin m M:ℚ) ≤ limit m M →
    (n,N) ≠ (m,M) → δ*X < (Nat.dist n m:ℝ) + Nat.dist N M := by
  obtain ⟨δ,hδ,hs⟩ := true_separation
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  refine ⟨min δ (1/(T+1:ℝ)),lt_min hδ (by positivity),?_⟩
  intro X hx n N m M hn h₁ h₂ h₃ h₄ hm h₅ h₆ h₇ h₈ hne
  have hc := Nat.le_ceil X
  by_cases h : T ≤ ⌈X⌉₊
  · have hu : ∀ k : ℕ, (k:ℝ) < 2*X → k < 2*⌈X⌉₊ := by
      intro k hk
      have ht := hk.trans_le (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
      exact_mod_cast ht
    exact lt_of_le_of_lt (mul_le_mul (min_le_left _ _) hc hx.le hδ.le)
      (hT _ h n N m M (Nat.ceil_le.mpr hn) (hu n h₁) h₂ h₃ h₄
        (Nat.ceil_le.mpr hm) (hu m h₅) h₆ h₇ h₈ hne)
  · have ht : X < T + (1:ℝ) := hc.trans_lt
      ((show (⌈X⌉₊:ℝ) < T by exact_mod_cast lt_of_not_ge h).trans (by linarith))
    have hl : 1 ≤ Nat.dist n m + Nat.dist N M := by
      by_contra! hv
      exact hne (Prod.ext (Nat.eq_of_dist_eq_zero (by omega : Nat.dist n m = 0))
        (Nat.eq_of_dist_eq_zero (by omega : Nat.dist N M = 0)))
    have hm' : 1/(T+1:ℝ)*X < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity), one_mul]
      exact ht
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le)
      hm').trans_le (by exact_mod_cast hl)

end OddZeta.Search

#lint+ docBlameThm
