module

import Batteries.Tactic.Lint
public import OddZeta.PhaseDeterminant
public import OddZeta.PhaseRankRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseColumns · v0.3.1

Weighted bounds for the six conic columns over a short power interval.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix
open scoped Topology


variable {Z X k b c d x y : ℝ}

/-- Finite size conditions shared by the points at a fixed offset. -/
structure Sizes (Z X k c d : ℝ) : Prop where
  /-- Spare powers of the slowly growing parameter absorb constants. -/
  large : 720 ≤ Z
  /-- Lower endpoint. -/
  start : 1 ≤ X
  /-- Slope of the restored phase. -/
  slope : |k| ≤ Z
  /-- Inverse-linear coefficient. -/
  first : |c| ≤ Z
  /-- Nonvanishing with a quantitative lower bound. -/
  nonzero : 1 ≤ Z * |c|
  /-- Inverse-square coefficient. -/
  second : |d| ≤ Z

/-- A point with a uniform inverse-cube error. -/
structure Close (Z X k b c d x y : ℝ) : Prop where
  /-- Left endpoint. -/
  left : X ≤ x
  /-- Right endpoint. -/
  right : x ≤ Z * X
  /-- Restored phase inequality. -/
  close : |y - (k*x+b+c/x+d/x^2)| ≤ Z / x^3

/-- The first two columns involving the displacement from the affine part. -/
theorem residual (s : Sizes Z X k c d) (p : Close Z X k b c d x y) :
    |y-k*x-b| ≤ Z^2/X ∧ |x*(y-k*x-b)-c-(d/c)*(y-k*x-b)| ≤ Z^4/X^2 := by
  have hz : 4 ≤ Z := by linarith [s.large]
  have h0 : 0 < Z := by linarith
  have hxl := p.left
  have hx := s.start.trans p.left
  have hX : 0 < X := by linarith [s.start]
  have hx0 : 0 < x := hX.trans_le p.left
  have hc : 0 < |c| := pos_of_mul_pos_right (by linarith [s.nonzero] : 0 < Z * |c|) h0.le
  let L := y-k*x-b
  let r := y-(k*x+b+c/x+d/x^2)
  have hr : |r| ≤ Z/x^3 := p.close
  have hu : |L - c/x| ≤ 2*Z/x^2 := by
    rw [show L-c/x = r+d/x^2 by unfold L r; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by positivity : 0 < x^2)]
    have he : Z / x^3 ≤ Z / x^2 := by gcongr; norm_num
    exact (add_le_add (hr.trans he) (div_le_div_of_nonneg_right s.second
      (sq_nonneg x))).trans_eq (by ring)
  constructor
  · change |L| ≤ _
    calc
      |L| = |(L-c/x)+c/x| := by ring_nf
      _ ≤ |L-c/x| + |c/x| := abs_add_le _ _
      _ ≤ 2*Z/x^2 + Z/x := by
        rw [abs_div,abs_of_pos hx0]
        exact add_le_add hu (div_le_div_of_nonneg_right s.first hx0.le)
      _ ≤ 2*Z/x + Z/x := by gcongr; exact le_self_pow₀ hx (by decide)
      _ = 3*Z/x := by ring
      _ ≤ _ := by gcongr; nlinarith
  · have hq : |d/c| ≤ Z^2 := by
      rw [abs_div,div_le_iff₀ hc,sq,mul_assoc]
      exact s.second.trans (le_mul_of_one_le_right h0.le s.nonzero)
    have hpc := abs_pos.mp hc
    change |x*L-c-(d/c)*L| ≤ _
    rw [show x*L-c-(d/c)*L = x*r - (d/c)*(L-c/x) by unfold L r; field_simp; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hx0,abs_mul]
    calc
      _ ≤ x * (Z/x^3) + Z^2 * (2*Z/x^2) := by gcongr
      _ = (Z+2*Z^3)/x^2 := by field_simp
      _ ≤ _ := by
        have : Z ≤ Z^3 := le_self_pow₀ (by linarith) (by decide)
        gcongr
        nlinarith only [this,mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ Z^3)]

/-- The height scales of the six columns, in their natural order. -/
def widths (Z X : ℝ) : Fin 6 → ℝ := ![1,Z*X,Z^2/X,(Z*X)^2,Z^4/X^2,Z^4/X^2]

/-- Product of the six scales. -/
theorem widths_prod (Z X : ℝ) (h : 0 < X) :
    ∏ j, widths Z X j = Z^13/X^2 := by
  simp [widths, Fin.prod_univ_succ]
  field_simp

/-- Rescaled row estimate, with no implicit constants. -/
theorem ordinary (s : Sizes Z X k c d) (p : Close Z X k b c d x y) (j : Fin 6) :
    |(feature x y ᵥ* shear k b c (d/c)) j| ≤ widths Z X j := by
  rw [restore_feature]
  have hx : 0 < x := zero_lt_one.trans_le (s.start.trans p.left)
  obtain ⟨hl,hm⟩ := residual s p
  fin_cases j
  · exact (abs_one (α := ℝ)).le
  · exact (abs_of_pos hx).le.trans p.right
  · exact hl
  · change |x^2| ≤ (Z*X)^2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hx.le p.right _
  · exact hm
  · change |(y-k*x-b)^2| ≤ Z^4/X^2
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans_eq (by rw [div_pow,←pow_mul])

end OddZeta.Search.Phase
end

#lint+ docBlameThm
