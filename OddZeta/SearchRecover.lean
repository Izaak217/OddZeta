module

import Batteries.Tactic.Lint
public import OddZeta.SearchDigitsBridge
public import OddZeta.SearchInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRecover · v0.3.1

Recover and validate the unique denominator-list point of a box, without enumerating either coordinate.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel PowerSeries

namespace Box

/-- Reconstructed third-order rational value. -/
def third (b : Box) (x : ℤ) : ℚ :=
  row 0 b.lo b.left + (state 4 b.left b.lo).1 0 * ((x:ℚ) / b.clearing) / 4

/-- Reconstructed fourth-order rational value. -/
def fourth (b : Box) (x y : ℤ) : ℚ :=
  let g := (state 4 b.left b.lo).1
  row 1 b.lo b.left +
    (g 1 * ((x:ℚ) / b.clearing) + g 0 * ((y:ℚ) / b.clearing)) / 12

/-- The third-order value at the hidden target is reconstructed exactly. -/
theorem third_eq {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N) :
    b.third (b.digit n N 0) = R 0 N n := by
  have hc : (b.clearing:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (clearing_pos hb).ne'
  have he := transfer_eq hb h 0
  rw [product_zero, show scale 0 = 4 by norm_num [scale]] at he
  rw [third, row_eq, (state_spec 4 b.left b.lo).1 0 (by decide), digit_eq hb h (by decide),
    mul_div_cancel_left₀ _ hc, he]
  ring

/-- The fourth-order value uses both recovered digits. -/
theorem fourth_eq {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N) :
    b.fourth (b.digit n N 0) (b.digit n N 1) = R 1 N n := by
  have hc : (b.clearing:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (clearing_pos hb).ne'
  have he := transfer_eq hb h 1
  rw [product_one, show scale 1 = 12 by norm_num [scale]] at he
  simp only [fourth, row_eq]
  rw [(state_spec 4 b.left b.lo).1 1 (by decide), (state_spec 4 b.left b.lo).1 0 (by decide),
    digit_eq hb h (by decide : 0 ≤ 1), digit_eq hb h (by decide : 1 ≤ 1),
    mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ hc, he]
  ring

/-- Executable search on one box. It takes only the four integral endpoints.
A failed decoding, invalid region or failed rational check returns no point. -/
def points (b : Box) : Finset (ℕ × ℕ) :=
  match b.recoverDigits with
  | none => ∅
  | some (x,y) => b.invert (b.third x) (b.fourth x y)

/-- Unconditional bound on output size from the uniqueness of the actual rows. -/
theorem points_card {b : Box} (hb : b.Valid) : b.points.card ≤ 1 := by
  rw [points]
  split
  · simp
  · exact invert_card hb _ _

/-- Every returned point satisfies the exact denominator threshold and region. -/
theorem points_sound {b : Box} (hb : b.Valid) {n N : ℕ} (h : (n,N) ∈ b.points) :
    b.admissible n N = true := by
  rw [points] at h
  split at h
  · simp at h
  · exact ((mem_invert hb).mp h).1

/-- A target passing the rational filter is always recovered when the
explicit arithmetic gap holds at that point. -/
theorem points_complete {b : Box} (hb : b.Valid) (hl : 7 ≤ b.hi) {n N : ℕ}
    (ha : b.admissible n N = true) (hg : b.Gap n N) : (n,N) ∈ b.points := by
  have h := ((admissible_iff _ _ _).mp ha).1.1
  rw [points, recoverDigits_spec hb hl h hg]
  exact (mem_invert hb).mpr ⟨ha,(third_eq hb h).symm,(fourth_eq hb h).symm⟩

/-- A single box cannot contain two distinct valid points with the recovery margin. -/
theorem unique {b : Box} (hb : b.Valid) (hl : 7 ≤ b.hi) {n N m M : ℕ}
    (ha : b.admissible n N = true) (hg : b.Gap n N)
    (ha' : b.admissible m M = true) (hg' : b.Gap m M) : n = m ∧ N = M :=
  Prod.mk.inj (card_le_one.mp (points_card hb) _ (points_complete hb hl ha hg)
    _ (points_complete hb hl ha' hg'))

end Box

end OddZeta.Search

#lint+ docBlameThm
