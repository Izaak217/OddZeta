module

import Batteries.Tactic.Lint
public import OddZeta.SearchMatrixBatch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchMatrixWidths · v0.3.1

From the stored integer matrix to the actual reduced inputs of the remainder trees.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

open Kernel

/-- A sign bit for the numerator and unsigned magnitude widths for
the numerator and denominator, with one extra bit at exact powers of two. -/
def rationalBits (x : ℚ) : ℕ := E x.num.natAbs + 2 + (E x.den+1)

/-- Reduction of an integral ratio cannot enlarge either operand. -/
theorem ratio_width (a : ℤ) {d : ℕ} (hd : 0 < d) :
    rationalBits ((a:ℚ)/d) ≤ E a.natAbs + 2 + (E d+1) := by
  rw [rationalBits,← Rat.mkRat_eq_div,Rat.num_mkRat,Rat.den_mkRat,
    ite_eq_right hd.ne',ite_eq_right hd.ne']
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (Int.natAbs_ediv_le_natAbs _ _)) _)
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.div_le_self _ _)) _)

/-- Either top-row coefficient with its common denominator fits the
total signed size of the matrix. -/
theorem entry_width {v : Node} (hd : 0 < v.d) {i : ℕ} (hi : i ≤ 4) :
    rationalBits (v.coeffAt i) ≤ size v ∧ rationalBits ((v.b i:ℚ)/v.d) ≤ size v := by
  have h := single_le_sum (s := range 5) (f := fun j =>
    E (v.a j).natAbs+2+(E (v.b j).natAbs+2)) (fun j _ => Nat.zero_le _)
    (show i ∈ range 5 by rw [mem_range]; omega)
  have ha := ratio_width (v.a i) hd
  have hb := ratio_width (v.b i) hd
  unfold Node.coeffAt size
  omega

/-- The normalized upper-right coefficient gives precisely the first
rational sent to the local remainder calculation. -/
theorem sixty_row (v : Node) (hd : 0 < v.d) :
    60*v.rowAt 4 = (v.b 4:ℚ)/v.d := by
  rw [Node.rowAt,show scale 4 = 60 by norm_num [scale]]
  have h : (v.d:ℚ) ≠ 0 := by positivity
  field_simp

/-- Input width of the three reduced rationals for all the p^11 trees. -/
def cornerBits (v : Node) : ℕ :=
  rationalBits (60*v.rowAt 4) + rationalBits (v.coeffAt 4) + rationalBits (v.coeffAt 3)

/-- This bound includes all three reduced denominators, even when the
balanced product had a common denominator. -/
theorem corner_bound {u n X : ℕ} (hu : 0 < u) (hN : u ≤ 6*X) (hn : n ≤ 2*X) :
    cornerBits (evaluate u n) ≤ Work.rowWidth 14 X := by
  have hd := (evaluate_spec hu n).1
  have h₁ := entry_width hd (by decide : 4 ≤ 4)
  have h₂ := entry_width hd (by decide : 3 ≤ 4)
  have h₃ := root_bound hu hN hn
  rw [cornerBits,sixty_row _ hd]
  unfold Work.rowWidth at *
  nlinarith only [h₁.1,h₁.2,h₂.1,h₃,Nat.zero_le (size (evaluate u n))]

/-- The model envelope covers the three full rational inputs together
with the aggregate strip, reconstruction and remainder data of each tile. -/
theorem cut_input_bound {X : ℕ} (hx : 0 < X) {z : ℕ × ℕ} (hz : z ∈ retained X) :
    let b := cut X z
    cornerBits (evaluate b.left b.lo) + Width.tileData X b ≤ Work.rowWidth 15 X := by
  have h := cut_valid hz
  have hh := cut_bounds hx (z := z) (n := (cut X z).lo) (N := (cut X z).left)
    ⟨le_rfl,h.2.1,le_rfl,h.2.2.2⟩
  have h₁ := corner_bound h.2.2.1 hh.2.2.2.le hh.2.1.le
  have h₂ := Width.tileData_bound hx hz
  dsimp only
  refine (Nat.add_le_add h₁ h₂).trans ?_
  unfold Work.rowWidth
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Split

end OddZeta.Search

#lint+ docBlameThm
