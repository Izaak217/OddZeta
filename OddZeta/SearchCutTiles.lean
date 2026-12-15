module

import Batteries.Tactic.Lint
public import OddZeta.SearchTiles
public import OddZeta.SearchFastList
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCutTiles · v0.3.1

The exact clipped partition and a fixed number of comparisons for intersecting the search region.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Truncate both end tiles to the half-open dyadic rectangle. -/
def cut (X : ℕ) (z : ℕ × ℕ) : Box :=
  let b := tile X z.1 z.2
  ⟨b.lo,min b.hi (2*X-1),b.left,min b.right (6*X-1)⟩

/-- A purely arithmetic test for whether a closed tile is nonempty and
meets the wedge. -/
def hit (b : Box) : Bool := decide (0 < b.lo ∧ b.lo ≤ b.hi ∧ 0 < b.left ∧
  b.left ≤ b.right ∧ b.lo ≤ b.right ∧ b.left < 3*b.hi)

/-- Indices of precisely the tiles that require testing. -/
def retained (X : ℕ) : Finset (ℕ × ℕ) := (indices X).filter (fun z => hit (cut X z))

/-- A positive integer point is obtained by the last feasible order and
the smallest allowed start there. -/
theorem hit_iff {b : Box} (hl : 0 < b.lo) (hu : 0 < b.left) :
    hit b = true ↔ ∃ n N, b.Inside n N ∧ n ≤ N ∧ N < 3*n := by
  rw [hit, decide_eq_true_eq]
  simp only [Box.Inside]
  constructor
  · intro h
    exact ⟨min b.hi b.right,max b.left (min b.hi b.right),by omega⟩
  · rintro ⟨n,N,h⟩
    omega

/-- Membership is equivalent to the exact geometric intersection condition. -/
theorem retained_iff {X : ℕ} (hx : 0 < X) {z : ℕ × ℕ} :
    z ∈ retained X ↔ z ∈ indices X ∧
      ∃ n N, (cut X z).Inside n N ∧ n ≤ N ∧ N < 3*n := by
  have h := tile_valid hx z.1 z.2
  rw [retained, mem_filter, hit_iff (b := cut X z) h.1 h.2.2.1]

/-- Every retained box has positive lower endpoints and nonnegative lengths. -/
theorem cut_valid {X : ℕ} {z : ℕ × ℕ} (hz : z ∈ retained X) : (cut X z).Valid := by
  have h := (mem_filter.mp hz).2
  rw [hit, decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- All points of a retained tile lie in the half-open dyadic rectangle. -/
theorem cut_bounds {X n N : ℕ} (hx : 0 < X) {z : ℕ × ℕ} (h : (cut X z).Inside n N) :
    X ≤ n ∧ n < 2*X ∧ X ≤ N ∧ N < 6*X := by
  simp only [Box.Inside, cut, tile, offset] at h
  omega

/-- All wedge points in the dyadic block are covered. -/
theorem retained_cover {X n N : ℕ} (hx : 0 < X) (hl : X ≤ n) (hu : n < 2*X)
    (ha : n ≤ N) (hb : N < 3*n) :
    ∃ z ∈ retained X, (cut X z).Inside n N := by
  obtain ⟨z,hz,h⟩ := tile_cover hl hu ha hb
  have ht : (cut X z).Inside n N := by
    simp only [cut, Box.Inside] at *
    omega
  exact ⟨z,(retained_iff hx).mpr ⟨hz,n,N,ht,ha,hb⟩,ht⟩

/-- The index determined by a point is unique. -/
theorem cut_index {X n N : ℕ} {z : ℕ × ℕ} (h : (cut X z).Inside n N) :
    z = ((n-X)/side X,(N-X)/side X) := by
  simp only [Box.Inside, cut, tile, offset] at h
  have he : ∀ i t : ℕ, X + i*side X ≤ t → t ≤ X + i*side X + (side X-1) →
      i = (t-X)/side X := by
    intro i t hl hu
    have hs := side_pos X
    apply le_antisymm
    · exact (Nat.le_div_iff_mul_le hs).mpr (by omega)
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hs, Nat.succ_mul]
      omega
  exact Prod.ext (he z.1 n (by omega) (by omega)) (he z.2 N (by omega) (by omega))

/-- Truncation cannot increase the length of a path inside the box. -/
theorem cut_span (X : ℕ) (z : ℕ × ℕ) :
    (cut X z).span ≤ (tile X z.1 z.2).span := by
  simp only [cut, Box.span]
  omega

/-- The global sieve up to eight times the dyadic scale suffices, including
new primes introduced by lowering one of the two upper endpoints. -/
theorem cut_prime_bound {X : ℕ} {z : ℕ × ℕ} (hz : z ∈ retained X)
    {p : ℕ} (hp : p ∈ (cut X z).primes) : p < 8*X := by
  have h := (mem_filter.mp hz).1
  simp only [indices, mem_product, mem_range, Nat.lt_succ_iff] at h
  have h₁ := (Nat.le_div_iff_mul_le (side_pos X)).mp h.1
  have h₂ := (Nat.le_div_iff_mul_le (side_pos X)).mp h.2
  have h₃ := (Box.mem_primes.mp hp).2.1
  simp only [cut, tile, offset] at h₃
  omega

/-- Reuse a single set of primes for all boxes. -/
theorem primes_reuse {X : ℕ} {z : ℕ × ℕ} (hz : z ∈ retained X) :
    let b := cut X z
    b.primes = ((range (8*X)).filter Nat.Prime).filter fun p =>
      b.hi < p ∧ b.right < p ∧ p < b.lo + b.left ∧ ¬ (2*b.lo ≤ p ∧ p ≤ 2*b.hi) := by
  dsimp only
  ext p
  rw [mem_filter, mem_filter, mem_range]
  constructor
  · intro hp
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := Box.mem_primes.mp hp
    exact ⟨⟨cut_prime_bound hz hp,h₄⟩,h₁,h₂,h₃,h₅⟩
  · rintro ⟨⟨_,h₁⟩,h₂,h₃,h₄,h₅⟩
    exact Box.mem_primes.mpr ⟨⟨h₂,h₃⟩,h₄,h₁,h₅⟩

end OddZeta.Search

#lint+ docBlameThm
