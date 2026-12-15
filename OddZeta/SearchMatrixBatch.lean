module

import Batteries.Tactic.Lint
public import OddZeta.SearchMatrixSearch
public import OddZeta.SearchTheorem
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchMatrixBatch · v0.3.1

Exact agreement of the balanced integer implementation with the complete Appendix A.1 output.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

open Filter

/-- Matrix evaluation on the equal-size end tiles used by the original
integer procedure. The clipped procedure remains available as `search`. -/
def rectangle (X : ℕ) : Finset (ℕ × ℕ) :=
  ((indices X).biUnion fun z => points (tile X z.1 z.2)).filter
    fun z => X ≤ z.1 ∧ z.1 < 2*X

/-- No change of the retained outputs on the overhanging end tiles. -/
theorem rectangle_eq {X : ℕ} (hx : 0 < X) : rectangle X = listMod X := by
  unfold rectangle listMod
  congr 1
  exact biUnion_congr rfl (fun z _ => points_eq (tile_valid hx z.1 z.2))

/-- A single block, including the original finite small-index fallback. -/
def band (X : ℕ) : Finset (ℕ × ℕ) :=
  if 7 ≤ X then rectangle X else denominatorList X

/-- Exact equality on every dyadic scale, including the initial blocks. -/
theorem band_eq (X : ℕ) : band X = bandSearch X := by
  rw [band,bandSearch]
  split
  · exact rectangle_eq (by omega)
  · rfl

/-- Skip an empty block whose left endpoint is already above Y. -/
def allDen (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((range (E Y + 1)).biUnion fun j =>
    if 2^j ≤ Y then (band (2^j)).filter fun z => 2^j ≤ z.1 ∧ z.1 < 2*2^j
    else ∅).filter fun z => z.1 ≤ Y

/-- The extra binary guard only removes work outside the final range. -/
theorem allDen_eq (Y : ℕ) : allDen Y = Search.allDen Y := by
  ext z
  rw [allDen,Search.allDen,mem_filter,mem_filter,mem_biUnion,mem_biUnion]
  apply and_congr_left
  intro hy
  apply exists_congr
  intro j
  split
  · rw [band_eq]
  next h =>
    rw [mem_filter]
    simp only [notMem_empty, and_false, false_iff]
    rintro ⟨_,_,hl,_⟩
    exact h (hl.trans hy)

/-- Use the original phase enumeration with balanced evaluation of
the threshold part of the search. -/
def starts (Y : ℕ) : Finset (ℕ × ℕ) :=
  (allDen Y ∪ allPhases Y).filter fun z => z.1 ≤ Y ∧ z.1 ≤ z.2 ∧ z.2 < 3*z.1

/-- The start list is unchanged at every terminal order. -/
theorem starts_eq (Y : ℕ) : starts Y = Search.starts Y := by
  rw [starts,allDen_eq,Search.starts]

/-- Each start receives a matrix-based anchor and correction list. -/
def tags (z : ℕ × ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (corrections z.1 z.2 (rounded z.1 z.2)).image fun a => (z.1,z.2,a)

/-- A matrix implementation of the complete set of returned triples. -/
def batch (Y : ℕ) : Finset (ℕ × ℕ × ℤ) := (starts Y).biUnion tags

/-- Equality of the complete lists holds for every input bound, even
below the effective range of the asymptotic count theorems. -/
theorem batch_eq (Y : ℕ) : batch Y = Search.batch Y := by
  rw [batch,starts_eq,Search.batch,attachTags]
  apply biUnion_congr rfl
  intro z hz
  have h := (mem_filter.mp hz).2
  have hn : 0 < z.1 := by omega
  have hu : 0 < z.2 := hn.trans_le h.2.1
  rw [tags,Search.tags,corrections_eq _ hu,rounded_eq hn hu,correctionsMod_eq]

/-- Read a slice without running a separate search for each order. -/
def answers (Y n : ℕ) : Finset (ℕ × ℤ) :=
  ((batch Y).filter fun z => z.1 = n).image Prod.snd

/-- Agreement for every order and terminal cutoff. -/
theorem answers_eq (Y n : ℕ) : answers Y n = Search.answers Y n := by
  rw [answers,batch_eq,Search.answers]

/-- The balanced procedure cannot miss any true solution in the large
order range. This inclusion has no irrationality-measure hypothesis. -/
theorem answers_complete :
    ∀ᶠ n : ℕ in atTop, ∀ Y, n ≤ Y → ∀ N, n ≤ N → ∀ a,
      cost n N a ≤ Real.exp ((n:ℝ)/4) → (N,a) ∈ answers Y n := by
  simpa only [answers_eq] using Search.answers_complete

/-- A single dyadic enlargement covers every potential row of the
unclipped end tiles, including incorrect trial targets and either parity. -/
theorem extended_bounds {X : ℕ} (hx : 1 < X) {z : ℕ × ℕ} (hz : z ∈ indices X)
    {n u : ℕ} (h : Queries.near (tile X z.1 z.2) n u) :
    0 < n ∧ n ≤ 2*(2*X) ∧ 0 < u ∧ u ≤ 6*(2*X) := by
  simp only [indices,mem_product,mem_range,Nat.lt_succ_iff] at hz
  have h₁ := (Nat.le_div_iff_mul_le (side_pos X)).mp hz.1
  have h₂ := (Nat.le_div_iff_mul_le (side_pos X)).mp hz.2
  have hs : side X ≤ X := max_le (by omega) (Nat.div_le_self _ _)
  simp only [Queries.near,tile,offset] at h
  omega

/-- Transfer of the full output statement to the matrix-based search.
The uniform counts retain the explicit fixed-degree input at log 2. -/
theorem bounded_list (h : Asym.LogTwoMeasure) :
    (∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ Y, n ≤ Y →
      (answers Y n).card ≤ K ∧
      (∀ N a, n ≤ N → cost n N a ≤ Real.exp ((n:ℝ)/4) → (N,a) ∈ answers Y n) ∧
      (∀ N a, (N,a) ∈ answers Y n → n ≤ N ∧ N < 3*n) ∧
      (∀ N, ((answers Y n).filter (fun z => z.1 = N)).card ≤ 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ((batch Y).card:ℝ) ≤ C*Real.log Y) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ Y, ∀ X : ℝ, 0 < X →
      ∀ n N m M, (n,N) ∈ allDen Y → (m,M) ∈ allDen Y →
        X ≤ n → (n:ℝ) < 2*X → X ≤ m → (m:ℝ) < 2*X →
        (n,N) ≠ (m,M) → δ*X < (Nat.dist n m:ℝ) + Nat.dist N M) := by
  simpa only [answers_eq,batch_eq,allDen_eq] using Search.bounded_list h

end Split

end OddZeta.Search

#lint+ docBlameThm
