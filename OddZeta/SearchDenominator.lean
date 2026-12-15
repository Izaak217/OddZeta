module

import Batteries.Tactic.Lint
public import OddZeta.SearchRecover
public import OddZeta.SearchTiles
public import OddZeta.SingleRowBuckets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchDenominator · v0.3.1

The deterministic dyadic denominator search. Arithmetic margin estimates enter only in the completeness and separation steps.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

/-- Execute the local search once on each tile and keep exactly the
requested dyadic order interval. -/
def denominatorList (X : ℕ) : Finset (ℕ × ℕ) :=
  ((indices X).biUnion fun z => (tile X z.1 z.2).points).filter
    fun z => X ≤ z.1 ∧ z.1 < 2*X

/-- Every point returned by the algorithm has the required exact properties,
without any large-order assumption. -/
theorem denominator_sound {X n N : ℕ} (h : (n,N) ∈ denominatorList X) :
    X ≤ n ∧ n < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  obtain ⟨ht,hl,hu⟩ := mem_filter.mp h
  obtain ⟨z,_,hz⟩ := mem_biUnion.mp ht
  have hx : 0 < X := by change n < 2*X at hu; omega
  have he := Box.points_sound (tile_valid hx _ _) hz
  obtain ⟨⟨_,ha,hb⟩,hc⟩ := (Box.admissible_iff _ _ _).mp he
  exact ⟨hl,hu,ha,hb,hc⟩

/-- The margin for one dyadic block, used only as a proof obligation. -/
def blockMargin (δ : ℝ) (X : ℕ) : Prop :=
  ∀ b : Box, b.Valid → (b.span:ℝ) ≤ δ*X → ∀ n N : ℕ, X ≤ n → n < 2*X →
    b.admissible n N = true → b.Gap n N

/-- Completeness of the exact denominator list at every block whose tiles
lie within the verified arithmetic budget. -/
theorem denominator_complete {X : ℕ} (hx : 7 ≤ X) {δ : ℝ} (hm : blockMargin δ X)
    (hs : ∀ i j, ((tile X i j).span:ℝ) ≤ δ*X) {n N : ℕ}
    (h : X ≤ n ∧ n < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N) :
    (n,N) ∈ denominatorList X := by
  obtain ⟨hl,hu,ha,hb,hc⟩ := h
  obtain ⟨z,hz,hz'⟩ := tile_cover hl hu ha hb
  let b := tile X z.1 z.2
  have hv : b.Valid := tile_valid (by omega) _ _
  have ht : b.admissible n N = true := (Box.admissible_iff _ _ _).mpr ⟨⟨hz',ha,hb⟩,hc⟩
  have hg : b.Gap n N := hm b hv (hs _ _) n N hl hu ht
  have h7 : 7 ≤ b.hi := hx.trans (hl.trans hz'.2.1)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,hz,Box.points_complete hv h7 ht hg⟩,hl,hu⟩

/-- The minimal rectangle containing two grid points. -/
def hull (n N m M : ℕ) : Box :=
  ⟨min n m, max n m, min N M, max N M⟩

/-- The span of the hull equals exactly the integral Manhattan distance. -/
theorem hull_span (n N m M : ℕ) :
    (hull n N m M).span = Nat.dist n m + Nat.dist N M := by
  unfold hull Box.span Nat.dist
  dsimp only
  omega

/-- The same local reconstruction excludes distinct points of small distance
even across the boundary between two algorithmic tiles. -/
theorem block_separation {X : ℕ} (hx : 7 ≤ X) {δ : ℝ} (hm : blockMargin δ X)
    {a c : ℕ × ℕ} (ha : a ∈ denominatorList X) (hc : c ∈ denominatorList X) (hne : a ≠ c) :
    δ*X < (Nat.dist a.1 c.1:ℝ) + Nat.dist a.2 c.2 := by
  obtain ⟨n,N⟩ := a
  obtain ⟨m,M⟩ := c
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := denominator_sound ha
  obtain ⟨hm',h₅,h₆,h₇,h₈⟩ := denominator_sound hc
  let b := hull n N m M
  have hv : b.Valid := by simp only [b, hull, Box.Valid]; omega
  have hi : b.Inside n N := by simp only [b, hull, Box.Inside]; omega
  have hi' : b.Inside m M := by simp only [b, hull, Box.Inside]; omega
  have ht := (Box.admissible_iff _ _ _).mpr ⟨⟨hi,h₂,h₃⟩,h₄⟩
  have ht' := (Box.admissible_iff _ _ _).mpr ⟨⟨hi',h₆,h₇⟩,h₈⟩
  by_contra! he
  have hs : (b.span:ℝ) ≤ δ*X := by rw [show b = hull n N m M from rfl, hull_span, Nat.cast_add]; exact he
  have hf := hm b hv hs
  exact hne (Prod.ext_iff.mpr (Box.unique hv (hx.trans (hn.trans hi.2.1))
    ht (hf _ _ hn h₁ ht) ht' (hf _ _ hm' h₅ ht')))

/-- A pair of integers in the same coarse cell has bounded distance. -/
theorem same_bucket {X L n m : ℕ} (hx : 0 < X) (h : L*n/X = L*m/X) :
    L*Nat.dist n m < X := by
  rcases le_total n m with hn | hn
  · rw [Nat.dist_eq_sub_of_le hn, Nat.mul_sub]
    have := SingleRow.interval_gap hx h
    omega
  · rw [Nat.dist_eq_sub_of_le_right hn, Nat.mul_sub]
    have := SingleRow.interval_gap hx h.symm
    omega

/-- A uniform cardinality bound from the separation condition by an explicit
coarse partition into 2L by 6L cells. -/
theorem packing {X L : ℕ} (hx : 0 < X) (hl : 0 < L) {δ : ℝ}
    (hδ : 2 < δ*(L:ℝ)) (hs : ∀ a ∈ denominatorList X, ∀ c ∈ denominatorList X,
      a ≠ c → δ*X < (Nat.dist a.1 c.1:ℝ) + Nat.dist a.2 c.2) :
    (denominatorList X).card ≤ 12*L^2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun a => (L*a.1/X,L*a.2/X)
  let T := range (2*L) ×ˢ range (6*L)
  have hm : Set.MapsTo f (denominatorList X) T := by
    rintro ⟨n,N⟩ h
    obtain ⟨_,hn,_,hN,_⟩ := denominator_sound h
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hx).mpr ?_),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hx).mpr ?_)⟩
    · rw [mul_assoc, mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hn hl
    · rw [mul_assoc, mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (by omega : N < 6*X) hl
  have hi : (denominatorList X : Set (ℕ × ℕ)).InjOn f := by
    intro a ha c hc he
    by_contra hne
    have h₁ := same_bucket hx (show L*a.1/X = L*c.1/X from congrArg Prod.fst he)
    have h₂ := same_bucket hx (show L*a.2/X = L*c.2/X from congrArg Prod.snd he)
    have hu : (L:ℝ) * ((Nat.dist a.1 c.1:ℝ) + Nat.dist a.2 c.2) < 2*X := by
      rw [mul_add, two_mul]
      exact_mod_cast Nat.add_lt_add h₁ h₂
    nlinarith only [hu, mul_lt_mul_of_pos_left (hs a ha c hc hne)
      (by positivity : 0 < (L:ℝ)), mul_lt_mul_of_pos_right hδ (by positivity : 0 < (X:ℝ))]
  refine (card_le_card_of_injOn f hm hi).trans_eq ?_
  rw [show T = range (2*L) ×ˢ range (6*L) from rfl, card_product, card_range, card_range]
  ring

end OddZeta.Search

#lint+ docBlameThm
