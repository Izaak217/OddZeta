module

import Batteries.Tactic.Lint
public import OddZeta.SearchJoin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.SearchAnswers · v0.3.1

Finite rational outputs of the simultaneous search and their cardinalities.
-/

@[expose] public section

section
namespace OddZeta.Search

open Filter Finset Asym
open scoped Topology


/-- Produce corrections from an exact modular computation and a rational anchor. -/
def tags (z : ℕ × ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (correctionsMod z.1 z.2 (anchor z.1 z.2)).image fun a => (z.1,z.2,a)

/-- The number of corrections is bounded even before asymptotics apply. -/
theorem tags_card (z : ℕ × ℕ) : (tags z).card ≤ 2 := by
  unfold tags
  rw [correctionsMod_eq]
  exact card_image_le.trans (candidatesAt_card _ _)

/-- Attach all correction tags to a finite collection of starts. -/
def attachTags (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ × ℤ) := T.biUnion tags

/-- The exact support and the original correction criterion are both preserved. -/
theorem tags_spec {T : Finset (ℕ × ℕ)} {n N : ℕ} {a : ℤ} :
    (n,N,a) ∈ attachTags T ↔ (n,N) ∈ T ∧ a ∈ candidatesAt n N := by
  constructor
  · intro hm
    obtain ⟨⟨r,s⟩,hr,ht⟩ := mem_biUnion.mp hm
    rw [tags,correctionsMod_eq] at ht
    obtain ⟨m,ha,he⟩ := mem_image.mp ht
    change (r,s,m) = (n,N,a) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨hr,ha⟩
  · rintro ⟨hm,ha⟩
    refine mem_biUnion.mpr ⟨(n,N),hm,?_⟩
    rw [tags,correctionsMod_eq]
    exact mem_image.mpr ⟨a,ha,rfl⟩

/-- Uniform finite cardinality comparison. -/
theorem attach_bound (T : Finset (ℕ × ℕ)) :
    (attachTags T).card ≤ T.card*2 := by
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum (s:=T) (fun z _ => tags_card z)).trans_eq
    (by rw [sum_const,smul_eq_mul])

/-- The actual batched algorithm visits just the starts on the two lists. -/
def batch (Y : ℕ) : Finset (ℕ × ℕ × ℤ) := attachTags (starts Y)

/-- Extract an individual order from the batch. -/
def answers (Y n : ℕ) : Finset (ℕ × ℤ) :=
  ((batch Y).filter fun z => z.1 = n).image Prod.snd

/-- Individual membership agrees with the batch. -/
theorem answers_iff {n N Y : ℕ} {a : ℤ} :
    (N,a) ∈ answers Y n ↔ (n,N,a) ∈ batch Y := by
  constructor
  · intro hm
    obtain ⟨⟨r,s,m⟩,hr,ht⟩ := mem_image.mp hm
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    change r = n at he
    change (s,m) = (N,a) at ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    subst r
    exact hr
  · intro hm
    exact mem_image.mpr ⟨(n,N,a),mem_filter.mpr ⟨hm,rfl⟩,rfl⟩

/-- Every returned start belongs to the prescribed strip. -/
theorem answers_strip {Y n N : ℕ} {a : ℤ} (h : (N,a) ∈ answers Y n) :
    n ≤ Y ∧ n ≤ N ∧ N < 3*n :=
  (mem_filter.mp (tags_spec.mp (answers_iff.mp h)).1).2

/-- All corrections over one start form a set of cardinality at most two. -/
theorem answers_two (Y n N : ℕ) :
    ((answers Y n).filter fun z => z.1 = N).card ≤ 2 := by
  refine (card_le_card ?_).trans ((card_image_le (f:=fun a => (N,a))).trans
    (candidatesAt_card n N))
  rintro ⟨s,a⟩ hm
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  change s=N at he
  subst s
  exact mem_image.mpr ⟨a,(tags_spec.mp (answers_iff.mp hm)).2,rfl⟩

/-- The search cannot omit any solution on or below the cost boundary. -/
theorem answers_complete :
    ∀ᶠ n : ℕ in atTop, ∀ Y, n ≤ Y → ∀ N, n ≤ N → ∀ a,
      cost n N a ≤ Real.exp ((n:ℝ)/4) → (N,a) ∈ answers Y n := by
  filter_upwards [starts_complete] with n hc
  intro Y hy N hn a ha
  exact answers_iff.mpr (tags_spec.mpr (hc Y hy N hn a ha))

/-- One bound works for every order and every later terminal cutoff. -/
theorem answers_bound (h : LogTwoMeasure) : ∃ K : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ Y, (answers Y n).card ≤ K := by
  obtain ⟨K,hK⟩ := starts_slice h
  refine ⟨K*2,?_⟩
  filter_upwards [hK] with n hn
  intro Y
  refine card_image_le.trans ((card_le_card ?_).trans
    ((attach_bound _).trans (Nat.mul_le_mul_right _ (hn Y))))
  rintro ⟨r,s,m⟩ hm
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  obtain ⟨ht,ha⟩ := tags_spec.mp hm
  exact tags_spec.mpr ⟨mem_filter.mpr ⟨ht,he⟩,ha⟩

/-- Total number of triples actually produced, including any false positives. -/
theorem batch_card (h : LogTwoMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ((batch Y).card:ℝ) ≤ C*Real.log Y := by
  obtain ⟨C,hC,hc⟩ := starts_card h
  refine ⟨2*C,by positivity,?_⟩
  intro Y hy
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (attach_bound (starts Y))
  push_cast at hb
  unfold batch
  linarith [hc Y hy]

end OddZeta.Search
end

#lint+ docBlameThm
