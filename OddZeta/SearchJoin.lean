module

import Batteries.Tactic.Lint
public import OddZeta.SearchAllDen
public import OddZeta.PhaseEnumeration
public import OddZeta.PhaseMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.SearchJoin · v0.3.1

The two starting-point searches on one range, with their uniform bounds.
-/

@[expose] public section

section
namespace OddZeta.Search

open Filter Finset Asym
open scoped Topology


/-- Convert every retained phase offset back to a starting point. -/
def allPhases (Y : ℕ) : Finset (ℕ × ℕ) :=
  (Phase.through Y).image fun z => (z.1,z.1+z.2)

/-- The phase search has its exact finite meaning. -/
theorem allPhases_spec {Y n N : ℕ} :
    (n,N) ∈ allPhases Y ↔ 2 ≤ n ∧ n ≤ Y ∧ n ≤ N ∧ Phase.Pass n (N-n) := by
  constructor
  · intro h
    obtain ⟨⟨r,e⟩,he,hq⟩ := mem_image.mp h
    change (r,r+e) = (n,N) at hq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    obtain ⟨hl,hr,hp⟩ := Phase.through_spec.mp he
    exact ⟨hl,hr,by omega,by simpa using hp⟩
  · rintro ⟨hl,hr,hn,hp⟩
    exact mem_image.mpr ⟨(n,N-n),Phase.through_spec.mpr ⟨hl,hr,hp⟩,
      Prod.ext rfl (Nat.add_sub_of_le hn)⟩

/-- Uniform uniqueness at a fixed order, independent of the final cutoff. -/
theorem allPhases_slice (h : LogTwoMeasure) :
    ∀ᶠ n : ℕ in atTop, ∀ Y,
      ((allPhases Y).filter fun z => z.1 = n).card ≤ 1 := by
  filter_upwards [Phase.unique h] with n hn
  intro Y
  apply card_le_one.mpr
  rintro ⟨r,N⟩ ha ⟨s,M⟩ hb
  obtain ⟨ha,h₁⟩ := mem_filter.mp ha
  obtain ⟨hb,h₂⟩ := mem_filter.mp hb
  change r = n at h₁
  change s = n at h₂
  subst r s
  obtain ⟨_,_,ha,he⟩ := allPhases_spec.mp ha
  obtain ⟨_,_,hb,hf⟩ := allPhases_spec.mp hb
  have heq := hn _ _ he hf
  exact Prod.ext rfl (show N = M by omega)

/-- The combined list before corrections, restricted to the target strip. -/
def starts (Y : ℕ) : Finset (ℕ × ℕ) :=
  (allDen Y ∪ allPhases Y).filter fun z => z.1 ≤ Y ∧ z.1 ≤ z.2 ∧ z.2 < 3*z.1

/-- Exact criterion on every sufficiently large row, for any terminal cutoff. -/
theorem starts_spec :
    ∀ᶠ n : ℕ in atTop, ∀ Y N, (n,N) ∈ starts Y ↔
      n ≤ Y ∧ n ≤ N ∧ N < 3*n ∧
      ((qmin n N:ℚ) ≤ limit n N ∨ Phase.Pass n (N-n)) := by
  filter_upwards [allDen_spec,eventually_ge_atTop (2:ℕ)] with n hs hn
  intro Y N
  rw [starts,mem_filter,mem_union,hs,allPhases_spec]
  simp only [hn,true_and]
  tauto

/-- Every solution of the cost inequality survives the two-stage search. -/
theorem starts_complete :
    ∀ᶠ n : ℕ in atTop, ∀ Y, n ≤ Y → ∀ N, n ≤ N → ∀ a,
      cost n N a ≤ Real.exp ((n:ℝ)/4) → (n,N) ∈ starts Y ∧ a ∈ candidatesAt n N := by
  filter_upwards [starts_spec,Phase.cover] with n hs hc
  intro Y hy N hn a ha
  obtain ⟨hu,hm,hp⟩ := hc N hn a ha
  exact ⟨(hs Y N).mpr ⟨hy,hn,hu,hp⟩,hm⟩

/-- Uniform number of starts per order on the combined list. -/
theorem starts_slice (h : LogTwoMeasure) : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ Y,
    ((starts Y).filter fun z => z.1 = n).card ≤ K := by
  obtain ⟨K,hK⟩ := allDen_slice
  refine ⟨K+1,?_⟩
  filter_upwards [hK,allPhases_slice h] with n hd hp
  intro Y
  refine (card_le_card ?_).trans (card_union_le _ _ |>.trans (Nat.add_le_add (hd Y) (hp Y)))
  intro z hz
  rw [← filter_union]
  obtain ⟨hz,h'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,h'⟩

/-- Logarithmic output from the same search over the entire range. -/
theorem starts_card (h : LogTwoMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ((starts Y).card:ℝ) ≤ C*Real.log Y := by
  obtain ⟨C,hC,hc⟩ := allDen_card
  obtain ⟨D,hD,hd⟩ := Phase.through_card h
  refine ⟨C+D,by positivity,?_⟩
  intro Y hy
  have hi : (starts Y).card ≤ (allDen Y).card + (Phase.through Y).card :=
    (card_filter_le _ _).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [add_mul]
  exact (Nat.cast_le.mpr hi).trans (by rw [Nat.cast_add];exact add_le_add (hc Y hy) (hd Y hy))

end OddZeta.Search
end

#lint+ docBlameThm
