module

import Batteries.Tactic.Lint
public import OddZeta.SearchBox
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchTiles · v0.3.1

Explicit dyadic tiling and its size. The side is the integer quotient by the square of the binary ceiling logarithm.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

/-- Side length, with a singleton fallback for the few small indices. -/
def side (X : ℕ) : ℕ := max 1 (X / (E X)^2)

/-- Every tile has positive side. -/
theorem side_pos (X : ℕ) : 0 < side X := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Starting corner of a tile in either coordinate. -/
def offset (X i : ℕ) : ℕ := X + i * side X

/-- Closed integral tile. Extending the final tiles to equal side length
does not affect the returned list, which is clipped to the dyadic interval. -/
def tile (X i j : ℕ) : Box :=
  ⟨offset X i, offset X i + (side X - 1), offset X j, offset X j + (side X - 1)⟩

/-- Indices of all the tiles required for the two-dimensional search. -/
def indices (X : ℕ) : Finset (ℕ × ℕ) :=
  range (X/side X+1) ×ˢ range (5*X/side X+1)

/-- Every positive dyadic block uses only valid tiles. -/
theorem tile_valid {X : ℕ} (hx : 0 < X) (i j : ℕ) : (tile X i j).Valid := by
  simp only [Box.Valid, tile, offset]
  omega

/-- Each tile has exactly twice the side minus two elementary steps. -/
theorem tile_span (X i j : ℕ) : (tile X i j).span = 2*(side X-1) := by
  simp only [tile, Box.span]
  omega

/-- Quotient calculation locating an index in a closed tile. -/
theorem locate_offset {X n : ℕ} (hn : X ≤ n) :
    offset X ((n-X)/side X) ≤ n ∧
      n ≤ offset X ((n-X)/side X) + (side X-1) := by
  have hh := Nat.div_add_mod (n-X) (side X)
  have ht := Nat.mod_lt (n-X) (side_pos X)
  rw [mul_comm] at hh
  unfold offset
  omega

/-- The index grid covers the whole admissible dyadic region. -/
theorem tile_cover {X n N : ℕ} (hl : X ≤ n) (hu : n < 2*X)
    (hn : n ≤ N) (hN : N < 3*n) :
    ∃ z ∈ indices X, (tile X z.1 z.2).Inside n N := by
  refine ⟨((n-X)/side X,(N-X)/side X), mem_product.mpr ⟨?_,?_⟩, ?_⟩
  · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-X ≤ X)))
  · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : N-X ≤ 5*X)))
  · exact ⟨(locate_offset hl).1, (locate_offset hl).2, locate_offset (hl.trans hn)⟩

/-- The number of side lengths needed to cover X is at most twice the square
of the binary ceiling logarithm for X greater than one. -/
theorem side_count {X : ℕ} (hx : 1 < X) : X < (2*(E X)^2) * side X := by
  have hE : 0 < E X := Nat.clog_pos (by decide) hx
  have hh := Nat.mod_lt X (pow_pos hE 2)
  have he := Nat.div_add_mod X ((E X)^2)
  have hm : X / (E X)^2 + 1 ≤ 2 * side X := by unfold side; omega
  have h := Nat.mul_le_mul_left ((E X)^2) hm
  nlinarith only [h, hh, he]

/-- An explicit fourth-degree polynomial in the ceiling logarithm bounds
the number of boxes. -/
theorem indices_card {X : ℕ} (hx : 1 < X) :
    (indices X).card ≤ 20*(E X)^4 := by
  have h₁ : X/side X < 2*(E X)^2 := (Nat.div_lt_iff_lt_mul (side_pos X)).mpr (side_count hx)
  have h₂ : 5*X/side X < 10*(E X)^2 := by
    rw [Nat.div_lt_iff_lt_mul (side_pos X)]
    nlinarith only [side_count hx]
  rw [indices, card_product, card_range, card_range]
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

/-- For every positive linear size budget all the chosen tiles fit it
at sufficiently large orders. -/
theorem tiles_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ i j, ((tile X i j).span:ℝ) ≤ δ*X := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  have hkp : 0 < k := by exact_mod_cast (by positivity : (0:ℝ) < 2/δ).trans hk
  filter_upwards [eventually_ge_atTop (2^k:ℕ)] with X hx
  intro i j
  have he : k ≤ E X := by
    simpa only [E, Nat.clog_pow 2 k (by decide)] using Nat.clog_mono_right 2 hx
  have he' := hkp.trans_le he
  have hq : k ≤ (E X)^2 := he.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ he')
  have ht : (side X-1)*k ≤ X := by
    refine (Nat.mul_le_mul (show side X-1 ≤ X/(E X)^2 by
      rw [side, Nat.sub_le_iff_le_add]
      exact max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hq).trans
      (Nat.div_mul_le_self _ _)
  have ht' : ((side X-1:ℕ):ℝ) * k ≤ X := by exact_mod_cast ht
  have hh := (div_lt_iff₀ hδ).mp hk
  rw [tile_span, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_left ht' hδ.le,
    mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℝ) (side X-1))]

end OddZeta.Search

#lint+ docBlameThm
