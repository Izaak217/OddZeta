module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSeek
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSplit · v0.3.1

Split a segment with a constant sign of the forward difference.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Endpoints of a half-open interval of natural numbers. -/
abbrev Segment := ℕ × ℕ

/-- A query belongs to the segment, with the right endpoint excluded. -/
def Inside (s : Segment) (i : ℕ) : Prop := s.1 ≤ i ∧ i < s.2

/-- Values on one segment all answer the same nonpositivity test. -/
def Homogeneous (f : ℕ → ℚ) (s : Segment) : Prop :=
  ∀ i j, Inside s i → Inside s j → (f i ≤ 0 ↔ f j ≤ 0)

/-- The first forward difference used in recursive sign partitioning. -/
def delta (f : ℕ → ℚ) (i : ℕ) : ℚ := f (i+1) - f i

/-- Select the monotone test from the direction of the first step. -/
def test (f : ℕ → ℚ) (s : Segment) (i : ℕ) : Bool :=
  decide ((f i ≤ 0) ↔ (delta f s.1 ≤ 0))

variable {s : Segment} {f : ℕ → ℚ} {d : ℕ}

/-- On a sign-homogeneous difference segment, the direction persists
between arbitrary ordered arguments. -/
theorem direction (h : Homogeneous (delta f) s) {i j : ℕ}
    (hl : s.1 ≤ i) (hij : i ≤ j) (hr : j < s.2) :
    (delta f s.1 ≤ 0 → f j ≤ f i) ∧ (¬ delta f s.1 ≤ 0 → f i ≤ f j) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  | succ j hij ih =>
    have he := h j s.1 ⟨hl.trans hij,by omega⟩ ⟨le_rfl,by omega⟩
    rw [delta,sub_nonpos] at he
    have ht := ih (by omega)
    exact ⟨fun hx => (he.mpr hx).trans (ht.1 hx),
      fun hx => (ht.2 hx).trans (le_of_not_ge (mt he.mp hx))⟩

/-- Monotonicity of the actual Boolean query sent to bisection. -/
theorem rising_test (h : Homogeneous (delta f) s) : Rising (test f s) s.1 s.2 := by
  intro i j hl hij hr
  simp only [test,decide_eq_true_eq]
  intro he
  obtain ⟨h₁,h₂⟩ := direction h hl hij hr
  exact ⟨fun h' => Classical.byContradiction fun hn => hn (he.mp ((h₂ hn).trans h')),
    fun h' => (h₁ h').trans (he.mpr h')⟩

/-- The cut point on one monotone segment. -/
def pivot (f : ℕ → ℚ) (d : ℕ) (s : Segment) : ℕ :=
  (seek (test f s) d s.1 s.2).1

/-- Split at one cut. Empty children are harmless and keep the count exact. -/
def halve (f : ℕ → ℚ) (d : ℕ) (s : Segment) : List Segment :=
  let k := pivot f d s
  [(s.1,k),(k,s.2)]

/-- The cut is valid on the whole parent segment. -/
theorem pivot_correct (h : Homogeneous (delta f) s)
    (ho : s.1 ≤ s.2) (hd : s.2-s.1 < 2^d) :
    Cut (test f s) s.1 s.2 (pivot f d s) := seek_correct d ho hd (rising_test h)

/-- Every child stays inside its parent, including empty children. -/
theorem child_bounds (h : Cut (test f s) s.1 s.2 (pivot f d s))
    {t : Segment} (ht : t ∈ halve f d s) :
    s.1 ≤ t.1 ∧ t.1 ≤ t.2 ∧ t.2 ≤ s.2 := by
  simp only [halve,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨le_rfl,h.left,h.right⟩
  · exact ⟨h.left,h.right,le_rfl⟩

/-- The two children fill the whole parent and do not overlap. -/
theorem child_cover (h : Cut (test f s) s.1 s.2 (pivot f d s)) (i : ℕ) :
    (∃ t ∈ halve f d s, Inside t i) ↔ Inside s i := by
  have hl := h.left
  have hr := h.right
  simp only [halve,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨t,rfl|rfl,ht⟩ <;> simp only [Inside] at * <;> omega
  · intro hi
    by_cases hh : i < pivot f d s
    · exact ⟨_,Or.inl rfl,hi.1,hh⟩
    · exact ⟨_,Or.inr rfl,le_of_not_gt hh,hi.2⟩

/-- Both children have constant sign even when the predicate never changes. -/
theorem child_sign (h : Cut (test f s) s.1 s.2 (pivot f d s))
    {t : Segment} (ht : t ∈ halve f d s) : Homogeneous f t := by
  intro i j hi hj
  have h₁ := h.spec i ((child_cover h i).mp ⟨t,ht,hi⟩).1 ((child_cover h i).mp ⟨t,ht,hi⟩).2
  have h₂ := h.spec j ((child_cover h j).mp ⟨t,ht,hj⟩).1 ((child_cover h j).mp ⟨t,ht,hj⟩).2
  have he : pivot f d s ≤ i ↔ pivot f d s ≤ j := by
    simp only [halve,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp only [Inside] at hi hj <;> omega
  have h₃ := h₁.trans (he.trans h₂.symm)
  by_cases hn : delta f s.1 ≤ 0
  · simpa [test,hn] using h₃
  · have ht' : 0 < f i ↔ 0 < f j := by simpa [test,hn] using h₃
    simpa only [not_lt] using not_congr ht'

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
